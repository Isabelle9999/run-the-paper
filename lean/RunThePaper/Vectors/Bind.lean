import RunThePaper.Artifact.Export
import RunThePaper.Spec.GRPO
import RunThePaper.Vectors.Enclosed

/-!
# Binding a linked spec to its document

What `rtp_vectors` links and how a suite answers to the spec document: the specs it links, each
read out of its definition's records when this file is built, the spec document `latest.json`
names, and the suite of one assignment. A linked spec's inputs are the constant
`rtp_vectors_inputs` names, and every option `rtp_variant` records comes with a check that the
spec's reading of the option's spelling gives that option's value, run before a suite is made.

A spec document is bound when the hash its file name says is the digest of its text and the source
digest it records is the digest of the module it names. A suite is the enclosed engine's at one
assignment, and a linked spec carries the proof that its enclosed evaluation encloses its
evaluation over the reals, so `enclosedSuite_encloses` covers every bound it writes.
-/

open Lean Elab Meta RunThePaper.Artifact

namespace RunThePaper.Vectors

/-- a spec as this executable links it, read out of its definition's records -/
structure Linked where
  /-- the definition -/
  decl : Name
  /-- the constant `rtp_vectors_inputs` names -/
  inputsName : Name
  /-- that constant's value -/
  inputs : Inputs
  /-- per variant and option as the artifact spells it, whether the reading of an assignment
  gives the field the value `rtp_variant` records for that option -/
  options : List (String × String × ((String → Option String) → Except String Bool))
  /-- the enclosed evaluation of the inputs encloses their evaluation over the reals -/
  sound : Sound inputs

/-- `linked% decl reading sound`: the spec of a definition, with the reading the inputs evaluate
at and the proof that their enclosed evaluation is sound -/
syntax (name := linkedTerm) "linked% " ident ident ident : term

/-- elaborate `linked%` from the records of the definition -/
@[term_elab linkedTerm] def elabLinked : Term.TermElab
  | `(linked% $d $r $p), _ => do
    let decl ← realizeGlobalConstNoOverloadWithInfo d
    let es := declared (← getEnv) decl
    let some n := es.findSome? (fun | .inputs n => some n | _ => none)
      | throwErrorAt d "{decl} has no rtp_vectors_inputs"
    let some s := (← signature decl).2 | throwErrorAt d "{decl} has no structure of variants"
    let optTy := mkApp (mkConst ``Option [0]) (mkConst ``String)
    let fn ← mkArrow (← mkArrow (mkConst ``String) optTy)
      (mkApp2 (mkConst ``Except [0, 0]) (mkConst ``String) (mkConst s))
    let reading ← instantiateMVars (← Term.elabTermEnsuringType r fn <*
      Term.synthesizeSyntheticMVarsNoPostponing)
    let fs ← fields decl
    let mut options := #[]
    for e in es do
      let .variant v := e | continue
      let some (f, t) := fs.find? (·.1.toString == v.name) | throwErrorAt d "{v.name} is not a field"
      for o in v.options do
        let ok ← withLocalDeclD `x (mkConst s) fun x => do
          mkLambdaFVars #[x] (← mkDecide (← mkEq (← mkProjection x f) o))
        let chk ← withLocalDeclD `opt (← mkArrow (mkConst ``String) optTy) fun opt => do
          mkLambdaFVars #[opt] (← mkAppM ``Except.map #[ok, mkApp reading opt])
        options := options.push
          (← mkAppM ``Prod.mk #[mkStrLit v.name, ← mkAppM ``Prod.mk #[mkStrLit (← encode t o), chk]])
    let ty ← Term.elabType (← `(String × String × ((String → Option String) → Except String Bool)))
    let want := mkApp (mkConst ``Sound) (mkConst n)
    let sound ← instantiateMVars (← Term.elabTermEnsuringType p want <*
      Term.synthesizeSyntheticMVarsNoPostponing)
    return mkApp5 (mkConst ``Linked.mk) (toExpr decl) (toExpr n) (mkConst n)
      (← mkListLit ty options.toList) sound
  | _, _ => throwUnsupportedSyntax

/-- the specs this executable links, by spec id -/
def registry : List (String × Linked) :=
  [("rtp:grpo", linked% GRPO.grpoObjective GRPO.reading grpo_sound)]

/-- refuse a reading that gives some recorded option another value: each option is read at the
assignment `base` with that variant at that option -/
def agrees (l : Linked) (base : List (String × String)) : Except String Unit := do
  for (n, o, ok) in l.options do
    unless ← ok (fun k => if k == n then some o else base.lookup k) do
      throw s!"the reading of {n}={o} is not the value rtp_variant records for it"

/-- the variants and options a linked spec records, in the order it records them -/
def recorded (l : Linked) : List (String × List String) :=
  (l.options.map (·.1)).eraseDups.map fun n =>
    (n, l.options.filterMap fun (m, o, _) => if m == n then some o else none)

/-- a variant of a spec document -/
structure Var where
  /-- the variant id, `rtp:<spec>:v:<name>` -/
  id : String
  /-- the field of the variants structure the definition reads the option by -/
  name : String
  /-- the options the variant offers -/
  options : List String
  /-- the option the paper's reading takes, when the document names one -/
  dflt : Option String

/-- one option per variant: the names the engines read them by, the ids the document writes -/
abbrev Choice := List (Var × String)

/-- the variants of a spec document, in the order it lists them -/
def vars (doc : Json) : Except String (List Var) := do
  let vs ← doc.getObjVal? "variants" >>= (·.getArr?)
  vs.toList.mapM fun v => do
    let id ← v.getObjValAs? String "id"
    let options ← (← v.getObjVal? "options" >>= (·.getArr?)).toList.mapM (·.getStr?)
    let name := (id.splitOn ":v:").getD 1 ""
    let dflt := (v.getObjValAs? String "default").toOption
    return { id, name, options, dflt }

/-- the input ports of a spec document's signature, in the order it lists them -/
def ports (doc : Json) : Except String (List String) := do
  let ps ← doc.getObjVal? "signature" >>= (·.getObjVal? "inputs") >>= (·.getArr?)
  ps.toList.mapM (·.getObjValAs? String "name")

/-- the default assignment: every variant at the option the document names as its default -/
def defaults (vs : List Var) : Except String Choice :=
  vs.mapM fun v =>
    match v.dflt with
    | some o => return (v, o)
    | none => throw s!"the variant {v.id} names no default"

/-- the suite of one assignment, the enclosed engine's, which the linked spec's `sound` covers;
the assignment written by variant id as the contract keys it -/
def suite (i : Inputs) (c : Choice) : Except String Suite := do
  let names := c.map fun (v, o) => (v.name, o)
  let s ← (enclosedSuite i names).mapError fun e =>
    s!"the suite {",".intercalate (names.map fun (n, o) => s!"{n}={o}")}: {e}"
  return { s with assignment := c.map fun (v, o) => (v.id, o) }

/-- every case of a suite names the signature's input ports, each of them once -/
def checked (ps : List String) (s : Suite) : Except String Suite := do
  for r in s.cases do
    let ns := r.inputs.map (·.1)
    unless ns.length == ps.length && ps.all ns.contains do
      throw s!"a case names the inputs {ns}, not the signature's {ps}"
  return s

/-- the spec document `latest.json` names, with the hash its file name says: the name must say
the digest of the document's text, which is the canonical form and one newline -/
def document (id : String) : IO (String × Json) := do
  let dir : System.FilePath := "../artifacts" / (id.dropPrefix "rtp:").toString
  let latest ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "latest.json")))
  let name ← IO.ofExcept (latest.getObjValAs? String "spec")
  let text ← IO.FS.readFile (dir / name)
  let digest := Sha256.digest (text.dropSuffix "\n").toString
  unless (name.splitOn ".").getD 1 "" == digest do
    throw (IO.userError s!"{name} holds the document of {digest}")
  return (digest, ← IO.ofExcept (Json.parse text))

/-- the spec document was exported from `text`, the text of the module it names: the source
digest it records is the digest of that text -/
def current (doc : Json) (text : String) : Except String Unit := do
  let l ← doc.getObjVal? "lean"
  let m ← l.getObjValAs? String "module"
  let some s := (l.getObjValAs? String "source").toOption
    | throw s!"the spec document records no source of {m}; run rtp export"
  unless s == Sha256.digest text do
    throw s!"the spec document's source is not the text of {m}; run rtp export"

end RunThePaper.Vectors
