"""Spec modules hold nothing that can pass off what the kernel did not check as checked.

The constructs `CLAUDE.md` forbids in `lean/RunThePaper/Spec/` (its Lean rules): axioms, `unsafe`,
`partial`, skipped kernel checks, `sorry` and native evaluation, and anything that defines or runs a
metaprogram: commands and terms that run code, syntax, macro and simproc definitions and
initializers. A spec module imports only Lean, the pinned libraries and this repository's artifact,
vectors, conformance and spec modules, so no helper outside `Spec/` brings notation in; it follows
every theorem with its axioms guard and filters no message out of a `#guard_msgs`. A spec module's
attributes, given with `@[...]` or `attribute [...]`, are only those in `ALLOWED`: every other one
(code the kernel never sees, as `implemented_by`, `extern` and `csimp`, elaborators, printers,
parsers and initializers among them) is refused. Comments, string and char literals and quoted names
do not count; the code in an interpolated string's braces does.
"""

import re
from pathlib import Path

import pytest

from rtp import check

SPEC = check.LEAN / "RunThePaper" / "Spec"
WORDS = (
    "axiom unsafe partial debug.skipKernelTC initialize builtin_initialize "
    "run_cmd run_tac run_meta run_elab by_elab elab elab_rules macro macro_rules syntax "
    "declare_syntax_cat notation infix infixl infixr prefix postfix simproc dsimproc simproc_decl "
    "sorry admit native_decide"
)
FORBIDDEN = re.compile(
    rf"(?<![\w.'])({'|'.join(map(re.escape, WORDS.split()))})(?![\w.'])"
    r"|#eval\b!?|#guard_msgs\s*\(|\+native\b|\bnative\s*:="
)
IMPORTS = [
    "Init",
    "Std",
    "Lean",
    "Batteries",
    "Mathlib",
    "NN",
    "FloatLib",
    "RunThePaper.Artifact",
    "RunThePaper.Vectors",
    "RunThePaper.Conform",
    "RunThePaper.Spec",
]
THEOREM = re.compile(r"(?<![\w.'])(?:theorem|lemma)\s+([\w.']+)")
GUARD = re.compile(r"#guard_msgs\s+in\s+#print\s+axioms\s+([\w.']+)")
ALLOWED = {"simp", "reducible", "irreducible", "inline"}
LIST = re.compile(r"@\[|(?<![\w.'])attribute\s*\[")  # an attribute list opens


def attributes(code: str) -> list[tuple[int, str]]:
    """Each attribute of each list in the code: the list's offset and the attribute's name."""
    out = []
    for m in LIST.finditer(code):
        j, level, items = m.end(), 0, [""]
        while j < len(code) and (level or code[j] != "]"):  # to the list's own closing bracket
            level += {"[": 1, "]": -1}.get(code[j], 0)
            if code[j] == "," and not level:
                items.append("")
            else:
                items[-1] += code[j]
            j += 1
        for item in items:
            words = [w for w in item.split() if w not in ("local", "scoped")]
            out.append((m.start(), words[0] if words else ""))
    return out


def findings(root: Path) -> list[str]:
    """Each forbidden construct in a module under `root`, as `path:line: construct`."""
    out = []
    for path in sorted(root.rglob("*.lean")):
        code = check.lean_code(path.read_text(encoding="utf-8"))
        found = [(m.start(), m.group(0)) for m in FORBIDDEN.finditer(code)]
        found += [(at, f"attribute {name}") for at, name in attributes(code) if name not in ALLOWED]
        header = check.HEADER.match(code + "\n")
        found += [
            (m.start(), f"import {m.group(1)}")
            for m in check.IMPORT.finditer(header.group() if header else "")
            if not any(m.group(1) == r or m.group(1).startswith(r + ".") for r in IMPORTS)
        ]
        guarded = set(GUARD.findall(code))
        found += [
            (m.start(), f"theorem {m.group(1)} has no axioms guard")
            for m in THEOREM.finditer(code)
            if m.group(1) not in guarded
        ]
        out += [
            f"{path.relative_to(root).as_posix()}:{code.count(chr(10), 0, at) + 1}: {what}"
            for at, what in sorted(found)
        ]
    return out


def test_spec_modules_hold_no_forbidden_construct() -> None:
    assert findings(SPEC) == []


@pytest.mark.parametrize(
    ("line", "found"),
    [
        ("axiom bad : False", "axiom"),
        ("unsafe def f : Nat := 1", "unsafe"),
        ("partial def f (n : Nat) : Nat := f n", "partial"),
        ("@[implemented_by g] def f : Nat := 1", "attribute implemented_by"),
        ('@[extern "c_f"] opaque f : Nat', "attribute extern"),
        ("set_option debug.skipKernelTC true in", "debug.skipKernelTC"),
        ("#eval 1", "#eval"),
        ("#eval! 1", "#eval!"),
        ("run_cmd pure ()", "run_cmd"),
        ("initialize r : IO.Ref Nat ← IO.mkRef 0", "initialize"),
        ('syntax "go" : tactic', "syntax"),
        ('macro "go" : tactic => `(tactic| rfl)', "macro"),
        ('notation "⟪" x "⟫" => x', "notation"),
        ("elab_rules : tactic | _ => pure ()", "elab_rules"),
        (
            "@[command_elab foo] def g : Lean.Elab.Command.CommandElab := fun _ => pure ()",
            "attribute command_elab",
        ),
        ("@[simp, builtin_term_elab foo] def h := 1", "attribute builtin_term_elab"),
        ("def x : Nat := by_elab return Lean.mkNatLit 1", "by_elab"),
        ("attribute [command_elab foo] g", "attribute command_elab"),
        ("attribute [local term_elab foo] g", "attribute term_elab"),
        ("@[init g] def f : IO Unit := pure ()", "attribute init"),
        ("@[command_parser] def p := 1", "attribute command_parser"),
        ("@[csimp] example : @f = @g := rfl", "attribute csimp"),
        ("simproc reduceFoo (foo _) := fun _ => pure .continue", "simproc"),
        ("def c : Char := '\"' axiom bad : False", "axiom"),
        ("def c : Char := '\\'' axiom bad : False", "axiom"),
        ('def s : String := r#"say "hi""# axiom bad : False', "axiom"),
        ("@[app_delab f] def d := 1", "attribute app_delab"),
        ("@[simp (config := [x]), command_elab foo] def g := 1", "attribute command_elab"),
        ("@[«command_elab» foo] def g := 1", "attribute command_elab"),
        ("set_option «debug».«skipKernelTC» true in", "debug.skipKernelTC"),
        ("example : 1 = 1 := by native_decide", "native_decide"),
        ("example : 1 = 1 := by decide +native", "+native"),
        ("example : 1 = 1 := by decide (config := { native := true })", "native :="),
        ("def f : Nat := sorry", "sorry"),
        ("#guard_msgs (drop all) in def f : Nat := 1", "#guard_msgs ("),
        ("theorem t : 1 = 1 := rfl", "theorem t has no axioms guard"),
        ('def «"» := 1 axiom bad : False', "axiom"),
        ("def «a--» := 3 axiom bad : False", "axiom"),
        ('def s : String := s!"{(by_elab pure (Lean.mkStrLit ""))}"', "by_elab"),
        ('def s : String := s!"a {"{"} b {(1 : Nat)}" axiom bad : False', "axiom"),
    ],
)
def test_a_forbidden_construct_is_refused(tmp_path: Path, line: str, found: str) -> None:
    (tmp_path / "Bad.lean").write_text(f"def ok : Nat := 1\n{line}\n", encoding="utf-8")
    assert [f.removeprefix("Bad.lean:2: ") for f in findings(tmp_path)] == [found]


def test_a_spec_imports_only_lean_the_pinned_libraries_and_this_repository(tmp_path: Path) -> None:
    text = """import Mathlib.Data.Real.Basic
import NN.Tensor
import RunThePaper.Artifact.Commands
import RunThePaper.Vectors.Grid
import RunThePaper.Spec.GRPO
import Probe.Helper
import RunThePaper.Checks.Commands
import NNX
"""
    (tmp_path / "I.lean").write_text(text, encoding="utf-8")
    assert findings(tmp_path) == [
        "I.lean:6: import Probe.Helper",
        "I.lean:7: import RunThePaper.Checks.Commands",
        "I.lean:8: import NNX",
    ]


def test_comments_strings_and_names_are_not_constructs(tmp_path: Path) -> None:
    text = """/-- the partial sums, a macro of the paper -/
def partialSums (axioms : Nat) : Nat := axioms -- unsafe in a comment
/- #eval 1 /- nested: syntax -/ still a comment: extern -/
def quote : String := "elab \\"macro\\" axiom"
def raw : String := r#"a "quoted" macro"#
def chars : List Char := ['a', '\\'', '"', '\\n']
def f' : Nat := 1
def g' (x' : Nat) : Nat := x' + f'
theorem t : partialSums 1 = 1 := rfl
def notpartial : Nat := 1
@[simp] theorem s : notpartial = 1 := rfl
@[reducible, inline] def r : Nat := 1
attribute [local simp] t
def «axiom of choice» : Nat := 1
def msg : String := s!"the {notpartial} of {"macro"} and «elab»"
#guard_msgs in #print axioms t
#guard_msgs in #print axioms s
def «sorry'» : Nat := 1
theorem «u» : 1 = 1 := rfl
#guard_msgs in #print axioms u
"""
    (tmp_path / "Ok.lean").write_text(text, encoding="utf-8")
    assert findings(tmp_path) == []


def test_lean_code_blanks_comments_and_strings_in_place() -> None:
    text = 'a -- b\n/- c /- d -/ e -/ f "g \\" h" i "j\nk" l r"m"\n\'"\' n'
    code = check.lean_code(text)
    assert len(code) == len(text)
    assert code.count("\n") == text.count("\n")  # lines kept, inside literals too
    assert code.split() == ["a", "f", "i", "l", "n"]
    assert check.lean_code('"unterminated') == " " * len('"unterminated')
    assert check.lean_code('r#"open') == " " * len('r#"open')
    assert check.lean_code("x' 'y") == "x' 'y"  # primes of names are no literals
    assert check.lean_code('s!"a {f {x}} b {"c"}" d').split() == ["s!", "f", "{x}", "d"]
    assert check.lean_code("«a b» c").split() == ["c"]
    assert check.lean_code("«debug».skipKernelTC «x y»") == "debug.skipKernelTC      "
