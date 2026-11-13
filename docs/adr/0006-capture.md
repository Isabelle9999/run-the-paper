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

- The child runs as `python -I` in a fresh empty folder, with an empty
  environment, its request on standard input, and a timeout of 300 s. The
  kernel contains it: `unshare` starts it in new user, network and process
  namespaces, so the child and every process it starts see only a loopback
  that is down, and all of them die with `unshare`, which is killed at the
  timeout, a process that started a session of its own among them. Where
  those namespaces cannot be made, on a platform other than Linux or without
  `unshare`, nothing runs and the capture is a rejection naming why.
- Before the target is loaded the child installs an audit hook that refuses
  every socket event, `subprocess.Popen`, `os.system`, `os.exec*`,
  `os.spawn*`, `os.posix_spawn`, `os.fork*` and `ctypes.dlopen`. It is a
  first refusal, not the containment: `_posixsubprocess.fork_exec` raises no
  audit event and passes it, which is why the namespaces are what holds. The
  target's printing goes to standard error, so the result alone is on
  standard output.
- What is contained is the network and the processes' lifetime. What is not:
  files the user can read stay readable and writable, as the namespace maps
  the user to its root, and native code runs with those rights. Capture code
  you do not trust only inside a container or a virtual machine.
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
  one that runs on those inputs.

## Consequences

- A capture is evidence like the artifacts: canonical text named by its
  hash, written only by `rtp capture`. It is no entry of the contract's
  models and carries no verdict; the conformance checker reads it.
- A target that does not load, does not take the spec's ports, does not
  export, mutates its inputs, or does not finish in time is a capture with a
  rejection, which the checker reads as `unsupported`.
- What a capture covers is the table and the adapter's kinds; widening it is
  a new rule with its own equality, never an approximation of an operator.
