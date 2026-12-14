import RunThePaper.Artifact.Export
import RunThePaper.Conform.Map
import RunThePaper.Spec.GRPO
import RunThePaper.Spec.DPO
import RunThePaper.Spec.PPO
import RunThePaper.Spec.KL
import RunThePaper.Spec.CrossEntropy
import RunThePaper.Vectors.Enclosed

/-!
# Binding a linked spec to its documents

What `rtp_vectors` and `rtp_conform` share: the specs they link, each read out of its definition's
records when this file is built, and the documents `latest.json` names. A linked spec's inputs are
the constant `rtp_vectors_inputs` names, its clause map the one `rtp_clause_map` names, and every
option `rtp_variant` records comes with a check that the spec's reading of the option's spelling
gives that option's value, run before a suite is made.

A spec document is bound when the hash its file name says is the digest of its text, the source
digest it records is the digest of the module it names, it is the linked definition's and it
records the linked variants; a suite file when its name says the digest of its text. A suite is the
enclosed engine's at one assignment, and a linked spec carries the proof that its enclosed
evaluation encloses its evaluation over the reals, so `enclosedSuite_encloses` covers every bound
it writes.
-/

open Lean Elab Meta RunThePaper.Artifact

namespace RunThePaper.Vectors

/-- a spec as the executables link it, read out of its definition's records -/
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
  /-- the clause map `rtp_clause_map` names -/
  map : Conform.ClauseMap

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
    let some m := es.findSome? (fun | .clauseMap m => some m | _ => none)
      | throwErrorAt d "{decl} has no rtp_clause_map"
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
    return mkAppN (mkConst ``Linked.mk) #[toExpr decl, toExpr n, mkConst n,
      ← mkListLit ty options.toList, sound, mkConst m]
  | _, _ => throwUnsupportedSyntax

/-- the specs the executables link, by spec id -/
def registry : List (String × Linked) :=
  [("rtp:grpo", linked% GRPO.grpoObjective GRPO.reading grpo_sound),
    ("rtp:dpo", linked% DPO.dpoLoss DPO.reading dpo_sound),
    ("rtp:ppo-clip", linked% PPO.ppoObjective PPO.reading ppo_sound),
    ("rtp:kl-estimators", linked% KL.klEstimate KL.reading kl_sound),
    ("rtp:cross-entropy", linked% CrossEntropy.crossEntropy CrossEntropy.reading ce_sound)]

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

/-- an assignment with the one option a `name=option` pair names taken instead -/
def choose (vs : List Var) (c : Choice) (pair : String) : Except String Choice := do
  let [n, o] := pair.splitOn "=" | throw s!"{pair} is no name=option"
  let some v := vs.find? (·.name == n) | throw s!"the spec declares no variant {n}"
  unless v.options.contains o do throw s!"{o} is no option of {v.id}"
  return c.map fun (w, old) => (w, if w.id == v.id then o else old)

/-- the assignment `name=option[,name=option]` names: the defaults with every option it names -/
def named (vs : List Var) (arg : String) : Except String Choice := do
  (arg.splitOn ",").foldlM (choose vs) (← defaults vs)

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

/-- a suite as a `Vectors` document of the spec of hash `h` -/
def vectorsDoc (h : String) (s : Suite) : Json :=
  (toJson s).mergeObj (Json.mkObj [("schemaVersion", toJson schemaVersion), ("specHash", toJson h)])

/-- the folder of a spec's artifacts, `lean/` being the working directory -/
def folder (id : String) : System.FilePath := "../artifacts" / (id.dropPrefix "rtp:").toString

/-- the file `latest.json` names under a key, with the hash its name says: the name must say the
digest of the file's text, which is the canonical form and one newline -/
def latestFile (id key : String) : IO (String × String) := do
  let latest ← IO.ofExcept (Json.parse (← IO.FS.readFile (folder id / "latest.json")))
  let name ← IO.ofExcept (latest.getObjValAs? String key)
  let text ← IO.FS.readFile (folder id / name)
  let digest := Sha256.digest (text.dropSuffix "\n").toString
  unless (name.splitOn ".").getD 1 "" == digest do
    throw (IO.userError s!"{name} holds the document of {digest}")
  return (digest, text)

/-- the spec document `latest.json` names, with its hash -/
def document (id : String) : IO (String × Json) := do
  let (digest, text) ← latestFile id "spec"
  return (digest, ← IO.ofExcept (Json.parse text))

/-- the hash of the suite `latest.json` names, the default assignment's -/
def committed (id : String) : IO String := return (← latestFile id "vectors").1

/-- the spec document was exported from `text`, the text of the module it names: the source
digest it records is the digest of that text -/
def current (doc : Json) (text : String) : Except String Unit := do
  let l ← doc.getObjVal? "lean"
  let m ← l.getObjValAs? String "module"
  let some s := (l.getObjValAs? String "source").toOption
    | throw s!"the spec document records no source of {m}; run rtp export"
  unless s == Sha256.digest text do
    throw s!"the spec document's source is not the text of {m}; run rtp export"

/-- the document `latest.json` names, as a linked spec is bound to it -/
structure Bound where
  /-- the document's hash -/
  hash : String
  /-- the document -/
  doc : Json
  /-- its variants, in its order -/
  vars : List Var
  /-- its signature's input ports, in its order -/
  ports : List String

/-- bind the spec `exe` links under `id` to its document, refusing a document of another text of
the module, of another definition or of other variants, and a reading that disagrees with the
records -/
def bound (exe id : String) (l : Linked) : IO Bound := do
  let (h, d) ← document id
  let lift {α : Type} (x : Except String α) : IO α := IO.ofExcept (x.mapError IO.userError)
  let m ← lift (d.getObjVal? "lean" >>= (·.getObjValAs? String "module"))
  lift (current d (← IO.FS.readFile (modToFilePath "." m.toName "lean")))
  let decl ← lift (d.getObjVal? "lean" >>= (·.getObjValAs? String "declaration"))
  unless decl == l.decl.toString do
    throw (IO.userError s!"{exe} links the inputs of {l.decl}, the document is {decl}'s")
  let vs ← lift (vars d)
  unless vs.map (fun v => (v.name, v.options)) == recorded l do
    throw (IO.userError s!"the document's variants are not the ones {l.decl} records")
  lift (agrees l ((← lift (defaults vs)).map fun (v, o) => (v.name, o)))
  return { hash := h, doc := d, vars := vs, ports := ← lift (ports d) }

end RunThePaper.Vectors
