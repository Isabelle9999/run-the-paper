"""Spec modules hold nothing that can pass off what the kernel did not check as checked.

The constructs `CLAUDE.md` forbids in `lean/RunThePaper/Spec/` (its Lean rules): axioms, `unsafe`,
`partial`, code the kernel never sees (`implemented_by`, `extern`, `csimp`), skipped kernel checks,
and anything that defines or runs a metaprogram: commands and terms that run code, syntax, macro
and simproc definitions, initializers, and elaborator, parser and initializer attributes, given
with `@[...]` or `attribute [...]`. Comments, string and char literals do not count.
"""

import re
from pathlib import Path

import pytest

from rtp import check

SPEC = check.LEAN / "RunThePaper" / "Spec"
WORDS = (
    "axiom unsafe partial implemented_by extern debug.skipKernelTC initialize builtin_initialize "
    "run_cmd run_tac run_meta run_elab by_elab elab elab_rules macro macro_rules syntax "
    "declare_syntax_cat notation infix infixl infixr prefix postfix simproc dsimproc simproc_decl"
)
ATTRIBUTES = "command_elab term_elab tactic macro delab app_unexpander export init csimp"
FORBIDDEN = re.compile(
    rf"(?<![\w.'])({'|'.join(map(re.escape, WORDS.split()))})(?![\w.'])"
    r"|#eval\b!?"
    rf"|(?:@\[|(?<![\w.'])attribute\s*\[)[^\]]*(?<![\w.'])"
    rf"({'|'.join(ATTRIBUTES.split())}|builtin_\w+|\w+_parser)(?![\w.'])"
)


def findings(root: Path) -> list[str]:
    """Each forbidden construct in a module under `root`, as `path:line: construct`."""
    out = []
    for path in sorted(root.rglob("*.lean")):
        code = check.lean_code(path.read_text(encoding="utf-8"))
        out += [
            f"{path.relative_to(root).as_posix()}:{code.count(chr(10), 0, m.start()) + 1}: "
            + " ".join(m.group(0).split())
            for m in FORBIDDEN.finditer(code)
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
        ("@[implemented_by g] def f : Nat := 1", "implemented_by"),
        ('@[extern "c_f"] opaque f : Nat', "extern"),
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
            "@[command_elab",
        ),
        ("@[simp, builtin_term_elab foo] def h := 1", "@[simp, builtin_term_elab"),
        ("def x : Nat := by_elab return Lean.mkNatLit 1", "by_elab"),
        ("attribute [command_elab foo] g", "attribute [command_elab"),
        ("attribute [local term_elab foo] g", "attribute [local term_elab"),
        ("@[init g] def f : IO Unit := pure ()", "@[init"),
        ("@[command_parser] def p := 1", "@[command_parser"),
        ("@[csimp] theorem f_eq : @f = @g := rfl", "@[csimp"),
        ("simproc reduceFoo (foo _) := fun _ => pure .continue", "simproc"),
        ("def c : Char := '\"' axiom bad : False", "axiom"),
        ("def c : Char := '\\'' axiom bad : False", "axiom"),
        ('def s : String := r#"say "hi""# axiom bad : False', "axiom"),
    ],
)
def test_a_forbidden_construct_is_refused(tmp_path: Path, line: str, found: str) -> None:
    (tmp_path / "Bad.lean").write_text(f"def ok : Nat := 1\n{line}\n", encoding="utf-8")
    assert [f.removeprefix("Bad.lean:2: ") for f in findings(tmp_path)] == [found]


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
#guard_msgs in #print axioms t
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
