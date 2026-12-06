# ADR 0006: Capture runs the target in a sandbox and lowers it to the IR

## Status

Accepted.

## Decision

`rtp capture <id> <target>` exports one function of an implementation with
`torch.export`, in a child process, and writes what it computes as graphs of
the tensor library's IR, `torchlean.ir.v1` kinds, in
`artifacts/<name>/captures/capture.<hash>.json`. A target is a file of this
repository, `<file.py>::<function>`, recorded with the SHA-256 of its bytes,
or a git repository at a full commit, `<path-or-url>@<commit>::<module>:<function>`,
cloned by git into a temporary folder before the child starts. The capture
names the spec and the default suite it was made against, the target with
the framework and its version, the format the inputs were fed in, the ports
mapped to the function's parameters, and the operators it lowered; or,
instead of graphs, the one rejection that stopped it.

## Rules

- The child runs as `python -I` with `HOME` and `TMPDIR` its own folder as
  its whole environment, its request on standard input, and a timeout of
  300 s. The kernel contains it: `unshare` starts it in new user, mount,
  network and process namespaces with a proc of the new process namespace,
  in a session of its own with no controlling terminal and with standard
  input a pipe. There, before the script runs, its root is replaced by an
  empty `tmpfs`, with `pivot_root`, and the old root is detached. Onto it an
  allowlist is bound back at its own paths and nothing else: the
  interpreter's file, its standard library and its shared library, the
  project's site-packages, `/usr/lib`, `/lib` and `/lib64` for the dynamic
  loader and the libraries it loads, `/dev/null`, `/dev/urandom`, the proc
  of the new process namespace, the script's folder, the target file's
  folder and the folder that holds the adapter alone. Never a repository
  root: not this repository's, whose suites, fixtures, checks and history
  hold the expected outputs, nor a clone's. The links on the way to what is
  bound back, the interpreter's among them, are made again, and where a
  folder bound back holds `private/`, `artifacts/`, `schema/`, `lean/` or
  `.git/` of this repository or of the target's clone, as the folder of a
  module at a clone's root does, they are masked in turn. Every mount is
  then made read-only with one
  recursive `mount_setattr`, a fresh empty `tmpfs` is mounted on the child's
  folder, the one writable path, and a user namespace nested in the first
  locks the mounts: the child keeps no right to make them writable again or
  to unmount them. The child and every process it starts see only a
  loopback that is down and only their own processes, and all of them die
  with `unshare`, which is killed at the timeout, a process that started a
  session of its own among them.
- Where those namespaces or mounts cannot be made, on a platform other than
  Linux, without `unshare`, on a kernel before 5.12, on a machine other than
  `x86_64` or `aarch64`, whose `pivot_root` number the jail does not know, or where the kernel
  refuses unprivileged user namespaces, nothing of the target runs: the
  command prints why and exits 1, and no capture is written.
- The result comes back on its own channel: a pipe whose write end is the
  child's one extra descriptor. The jail writes a first line on it once the
  mounts are locked, so a pipe without it means the sandbox was not made;
  the child writes its result after it. Standard output and standard error
  are one log, shown in a rejection's reason and never read as a result, so
  what the target prints or writes to descriptor 1 changes nothing judged.
- Before the target is loaded the child installs an audit hook that refuses
  every socket event, `subprocess.Popen`, `os.system`, `os.exec*`,
  `os.spawn*`, `os.posix_spawn`, `os.fork*` and `ctypes.dlopen`. It is a
  first refusal, not the containment: `_posixsubprocess.fork_exec` raises no
  audit event and passes it, which is why the namespaces are what holds.
- The threat model: the sandbox protects the repository, the checker, the
  artifacts, the user's files, terminal and network from the target, which writes
  only its own folder, gone when it ends, and reads only the allowlist bound
  back: its own folder, not a repository's suites, fixtures, checks or
  history, so a target cannot read the outputs it is judged against, the
  interpreter with its standard library and the project's packages, the
  system's libraries, two devices, its own processes, and its own request.
  No other file of the host is on its file system: not `/etc`, `/opt`,
  `/var`, `/usr/local`, `/sys`, the user's files or another user's. A
  read-only mount does not refuse a connection to a Unix socket, and libc
  reached through `ctypes` raises no audit event, so the empty root is what
  hides the host's sockets, a session bus among them, which could start a
  process outside the namespaces; a socket of the host's network namespace
  that is not on the file system is out of reach of the new one. The target
  has no terminal: its session has none, and neither `/dev/tty` nor
  `/dev/pts` is in the jail, so it can neither read the user's keys nor
  type into the user's shell. A module of a clone imports only from its own
  folder, since the clone's root is not bound back. What the target prints, and
  the text of its exception, is a rejection's reason and is committed with
  the capture and the verdict: it can carry only what the target can read.
- A verdict is about the code as it runs, and assumes the code does not act
  against the judge. The sandbox does not make the target honest: it runs in
  the process that writes its capture and in the process that writes its run
  record, and reaches the result pipe of each, so code that detects it is
  judged can write any graph and any outputs there, or return the
  reference's values, and no check inside its own process can prevent that;
  forging both records gives `consistent`. What the checks do is compare the
  captured graph with the code's own outputs, which catches real divergence,
  such as a lowering whose value differs from the eager kernel's: the
  capture compares the exported program bit for bit with the function's call
  on every judged case, and `rtp conform` runs the same target again
  through the black-box runner, in a sandbox process of its own, on the
  same suite, format and ports, and the white verdict names that run record
  beside its capture. A white verdict is printed only when every output of
  that run lies in the captured graph's enclosure at the format on every
  judged case; otherwise it is `unsupported`, `the target's outputs do not
  lie in its captured graph's enclosure at case <n>`, cases counted from 1
  here as in every capture rejection. A verdict is about the judged inputs
  either way.
- A target sits in a folder of its own inside its repository: one at the
  repository's top folder, whose folder bound back would be the root, is
  refused before anything of it runs.
- The adapter is the script `lake exe rtp_conform adapter` prints, the one the
  tensor library generates. Its entry point takes one user input, and a spec
  has several, so the child offers every exported node to the adapter on its
  own and records the adapter's kind or its refusal. A node the adapter
  accepts keeps its kind; a kind that needs a payload or a shape rule the
  capture does not carry, a matrix product among them, is a rejection.
- A refused node is lowered when the table writes it as IR kinds with the
  same value over the reals: division as a product with the reciprocal;
  `neg` and `rsub` as a difference from a constant; `clamp` as `min_elem` of
  `max_elem` with its bounds; a scalar operand as a constant broadcast to the
  output's shape, and operands of two shapes with an explicit `broadcast_to`;
  `unsqueeze` and `squeeze` as `reshape`; `std` and `var` with a correction as
  the sum of squared deviations from the mean times the reciprocal of the
  degrees of freedom, its root for `std`, the count a sum of ones in the graph
  less the correction, so no constant of the graph depends on the shape. Any other refused node makes the
  capture a rejection naming its ATen overload and its source line.
- A lowering keeps every correctly rounded result. The evaluator encloses
  every node with outward rounding, so each enclosure holds the node's value
  over the reals; the expression's last node is rounded outward from an
  interval that holds the operator's real value, so it holds the operator's
  value rounded down and rounded up, and the correctly rounded result lies
  between them. The enclosure is wider than the operator's own, never wrong.
- A scalar of the code is held as the format's value, the one the library's
  kernels compute with; a lifted constant as the exact rational of each of
  its floats. A node whose dtype is not the format's is a rejection.
- `log_softmax` is not in the table. `log` of `softmax` equals it over the
  reals, but the softmax entries can underflow to zero where the fused
  operator stays finite, and the enclosure of their logarithm is then
  unbounded: the graph would separate from the spec where the code does not.
  It is lowered only with `--lower log_softmax`, through the library's
  `run_decompositions`, and the capture records that it was.
- The function is exported once per distinct input shape among the judged
  cases of the default suite, fed the first such case, so each graph is the
  one that runs on those inputs. Before any lowering, the exported program
  and the function itself are called on that case and on every later judged
  case of its shape, which the request must list, and a program whose result
  differs from the call's in its shape, its dtype or a bit of an entry is a
  rejection naming the case: a white verdict judges the exported graph, and
  this ties it to what the function computed on the judged cases, not on
  every input.

## Consequences

- A capture is evidence like the artifacts: canonical text named by its
  hash, written only by `rtp capture`. It is no entry of the contract's
  models and carries no verdict; the conformance checker reads it.
- A target that does not load, does not take the spec's ports, does not
  export, mutates its inputs, or does not finish in time is a capture with a
  rejection, which the checker reads as `unsupported`.
- What a capture covers is the table and the adapter's kinds; widening it is
  a new rule with its own equality, never an approximation of an operator.
