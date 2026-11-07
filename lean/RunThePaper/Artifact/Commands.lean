import Lean.Elab.Command
import Lean.Util.CollectAxioms
import RunThePaper.Artifact.Extension
import RunThePaper.Artifact.Sha256

/-!
# The `rtp_*` commands

Each command elaborates every argument before it records anything, and records only against a
definition of the module it runs in whose signature exports: every explicit argument a tensor or
its one structure of variants, the value a tensor. A variant is a field of that structure; its
options and its default are values of the field's type. A clause names declared variants, quotes
the paper only by the SHA-256 of the quote, and names as its realization the definition or a
definition of its module the definition uses. A proved or refuted property names a theorem whose
statement mentions one of those; a refuted one states a negation. A record already declared is
refused. `#rtp_entries` prints a declaration's records as the exporter writes them, so a check
module can pin them under `#guard_msgs`.

```
rtp_variant grpoLoss stdNorm (options := [false, true]) (default := true) (reason := ambiguous)
rtp_clause grpoLoss "advantage" (kind := equation) (source := "eq. 3") (quote := "...")
  (evidence := ambiguous) (variants := [stdNorm]) (lean := grpoAdvantage)
rtp_property grpoLoss "the clipped ratio lies in the clip interval" (status := proved)
  (lean := clip_bounds)
#rtp_entries grpoLoss
```
-/

open Lean Elab Command Meta

namespace RunThePaper.Artifact

/-- record a variant: a field of the definition's structure of variants, with its readings -/
syntax (name := rtpVariant) "rtp_variant " ident ident " (" &"options" " := " "[" term,+ "]" ")"
  " (" &"default" " := " term ")" " (" &"reason" " := " ident ")" : command

/-- record a clause: a statement of the paper the definition realizes -/
syntax (name := rtpClause) "rtp_clause " ident str " (" &"kind" " := " ident ")"
  " (" &"source" " := " str ")" " (" &"quote" " := " str ")" " (" &"evidence" " := " ident ")"
  (atomic(" (" &"variants") " := " "[" ident,* "]" ")")? (" (" &"lean" " := " ident ")")? : command

/-- record a property of the definition and the theorem that settles it -/
syntax (name := rtpProperty) "rtp_property " ident str " (" &"status" " := " ident ")"
  (" (" &"lean" " := " ident ")")? : command

/-- print the records of a definition, as the exporter writes them -/
syntax (name := rtpEntries) "#rtp_entries " ident : command

/-- the tensor type, named without importing its library -/
def tensorName : Name := `TorchLean.Tensor

/-- the constructor of an enumeration a name spells -/
def choose {α : Type} [FromJson α] (what : String) (id : Ident) : CommandElabM α :=
  match fromJson? (Json.str id.getId.toString) with
  | .ok a => pure a
  | .error _ => throwErrorAt id "{id.getId} is not {what}"

/-- a shape written as a list of numerals and variables, as JSON -/
def shape (e : Expr) : MetaM Json := do
  let some (_, xs) := e.listLit? | throwError "shape {e} is not a list literal"
  let dims ← xs.mapM fun x => do
    if x.isFVar then
      return toJson (← x.fvarId!.getUserName).toString
    let some n ← evalNat x |>.run | throwError "dimension {x} is neither a numeral nor a variable"
    return toJson n
  return toJson dims

/-- the shape of a tensor type, if it is one -/
def tensorShape? (t : Expr) : MetaM (Option Json) := do
  if t.getAppFn.isConstOf tensorName && t.getAppNumArgs ≥ 2 then
    return some (← shape t.getAppArgs[1]!)
  return none

/-- the inputs and outputs of a definition, and its structure of variants: each explicit argument
is a tensor, an input, or the one structure of variants; the value, named `out`, is a tensor -/
def signature (decl : Name) : MetaM (Json × Option Name) := do
  forallTelescopeReducing (← getConstInfo decl).type fun xs out => do
    let mut inputs := #[]
    let mut variants := none
    for x in xs do
      let d ← x.fvarId!.getDecl
      unless d.binderInfo.isExplicit do continue
      if let some s ← tensorShape? d.type then
        if d.userName.hasMacroScopes then throwError "a tensor argument of {decl} has no name"
        inputs := inputs.push <| Json.mkObj [("name", d.userName.toString), ("shape", s),
          ("role", "input")]
        continue
      if let .const s [] ← whnf d.type then
        if isStructure (← getEnv) s && variants.isNone then
          variants := some s
          continue
      throwError "argument {d.userName} of {decl} is neither a tensor nor its one structure of variants"
    let some s ← tensorShape? out | throwError "the value of {decl} is not a tensor"
    return (Json.mkObj [("inputs", toJson inputs), ("parameters", toJson ([] : List Json)),
      ("outputs", toJson [Json.mkObj [("name", "out"), ("shape", s), ("role", "output")]])],
      variants)

/-- the fields of a definition's structure of variants, inherited ones included, with their types -/
def fields (decl : Name) : MetaM (List (Name × Expr)) := do
  let some s := (← signature decl).2 | return []
  let names := getStructureFieldsFlattened (← getEnv) s (includeSubobjectFields := false)
  withLocalDeclD `v (.const s []) fun v =>
    names.toList.mapM fun f => do
      let t ← inferType (← mkProjection v f)
      if t.hasFVar then throwError "the type of variant {f} depends on another variant"
      return (f, t)

/-- the definition a name resolves to: a definition of this module whose signature exports -/
def definition (id : Ident) : CommandElabM Name := do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some (.defnInfo _) := (← getEnv).find? decl | throwErrorAt id "{decl} is not a definition"
  if ((← getEnv).getModuleIdxFor? decl).isSome then
    throwErrorAt id "{decl} is declared in another module"
  let _ ← withRef id <| liftTermElabM (signature decl)
  return decl

/-- the definition and the definitions of its module its value uses, directly or through others -/
def parts (decl : Name) : CoreM NameSet := do
  let env ← getEnv
  let home := env.getModuleIdxFor? decl
  let mut seen : NameSet := {}
  let mut todo := #[decl]
  for _ in [0:env.constants.fold (fun n _ _ => n + 1) 1] do  -- each constant is visited once
    let some n := todo.back? | break
    todo := todo.pop
    if let some (.defnInfo i) := env.find? n then
      unless seen.contains n do
        seen := seen.insert n
        todo := todo ++ (i.value.getUsedConstants.filter (env.getModuleIdxFor? · == home))
  return seen

/-- the names of the variants already declared for a declaration -/
def declaredVariants (env : Environment) (decl : Name) : List String :=
  (entries env decl).toList.filterMap fun
    | .variant r => some r.name
    | _ => none

/-- a value of a type, elaborated with no error, sorry or hole, as Lean prints it by default -/
def value (t : Expr) (stx : Term) : CommandElabM String :=
  liftTermElabM <| Term.withoutErrToSorry do
    let e ← instantiateMVars (← Term.elabTermEnsuringType stx t <* Term.synthesizeSyntheticMVarsNoPostponing)
    if e.hasSorry || e.hasExprMVar then throwErrorAt stx "{stx} is not a value of {t}"
    return toString (← withOptions (fun _ => {}) (ppExpr e))

/-- refuse a record the declaration already has -/
def fresh (d : Ident) (decl : Name) (e : Entry) : CommandElabM Unit := do
  if (entries (← getEnv) decl).contains e then
    throwErrorAt d "this record of {decl} is already declared"

/-- elaborate `rtp_variant` -/
@[command_elab rtpVariant] def elabVariant : CommandElab
  | `(rtp_variant $d $field (options := [$opts,*]) (default := $dflt) (reason := $r)) => do
    let decl ← definition d
    let some (_, t) := (← liftTermElabM (fields decl)).find? (·.1 == field.getId)
      | throwErrorAt field "{field.getId} is not a field of the variants of {decl}"
    if (declaredVariants (← getEnv) decl).contains field.getId.toString then
      throwErrorAt field "variant {field.getId} of {decl} is already declared"
    let options ← opts.getElems.toList.mapM (value t)
    unless options.length ≥ 2 && options.eraseDups.length == options.length do
      throwErrorAt d "a variant has at least two distinct options"
    let default ← value t dflt
    unless options.contains default do throwErrorAt dflt "the default {default} is not an option"
    let reason ← choose "a reason" r
    modifyEnv (addRecord · decl (.variant { name := field.getId.toString, options, default, reason }))
  | _ => throwUnsupportedSyntax

/-- elaborate `rtp_clause` -/
@[command_elab rtpClause] def elabClause : CommandElab
  | `(rtp_clause $d $text (kind := $k) (source := $src) (quote := $q) (evidence := $e)
      $[(variants := [$vs,*])]? $[(lean := $l)]?) => do
    let decl ← definition d
    let kind ← choose "a kind" k
    let evidence ← choose "an evidence status" e
    let variants := (vs.map (·.getElems.toList)).getD [] |>.map (·.getId.toString)
    for v in variants do
      unless (declaredVariants (← getEnv) decl).contains v do
        throwErrorAt d "variant {v} of {decl} is not declared"
    if (evidence == .ambiguous || evidence == .inferred) && variants.isEmpty then
      throwErrorAt e "an {e.getId} clause names the variant that records the choice"
    if evidence == .unresolved && l.isSome then
      throwErrorAt e "an unresolved clause has no lean realization"
    let lean ← l.mapM fun l => do
      let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo l
      unless (← liftCoreM (parts decl)).contains n do
        throwErrorAt l "{n} is neither {decl} nor a definition of its module it uses"
      return n
    let r := Entry.clause ⟨kind, text.getString, src.getString, Sha256.digest q.getString,
      evidence, lean, variants⟩
    fresh d decl r
    modifyEnv (addRecord · decl r)
  | _ => throwUnsupportedSyntax

/-- elaborate `rtp_property` -/
@[command_elab rtpProperty] def elabProperty : CommandElab
  | `(rtp_property $d $stmt (status := $s) $[(lean := $proof)]?) => do
    let decl ← definition d
    let status ← choose "a status" s
    let lean ← proof.mapM fun proof => do
      let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo proof
      let info ← getConstInfo n
      unless info.isTheorem do throwErrorAt proof "{n} is not a theorem"
      unless info.type.getUsedConstants.any (← liftCoreM (parts decl)).contains do
        throwErrorAt proof "the statement of {n} mentions neither {decl} nor a definition it uses"
      if status == .refuted && !info.type.isAppOfArity ``Not 1 then
        throwErrorAt proof "the statement of {n} is not a negation"
      return n
    match status, lean with
    | .stated, some _ => throwErrorAt s "a stated property names no theorem"
    | .proved, none | .refuted, none => throwErrorAt s "a {s.getId} property names its theorem"
    | _, _ => pure ()
    let r := Entry.property { statement := stmt.getString, status, lean }
    fresh d decl r
    modifyEnv (addRecord · decl r)
  | _ => throwUnsupportedSyntax

/-- the axioms a constant depends on, sorted -/
def axiomsOf (n : Name) : MetaM (List String) := do
  return ((← collectAxioms n).toList.map toString).mergeSort

/-- a declaration's variants, clauses and properties as the artifact of a spec id writes them -/
def records (id : String) (es : Array Entry) : MetaM (Array Json × Array Json × Array Json) := do
  let mut variants := #[]
  let mut clauses := #[]
  let mut properties := #[]
  for r in es do
    match r with
    | .variant r =>
      variants := variants.push <| Json.mkObj [("id", s!"{id}:v:{r.name}"),
        ("options", toJson r.options), ("default", r.default), ("reason", toJson r.reason)]
    | .clause r =>
      clauses := clauses.push <| Json.mkObj [("id", s!"{id}:c{clauses.size + 1}"),
        ("kind", toJson r.kind), ("text", r.text),
        ("source", Json.mkObj [("locator", r.locator), ("quoteHash", r.quoteHash)]),
        ("evidence", toJson r.evidence), ("lean", toJson (r.lean.map toString)),
        ("variants", toJson (r.variants.map fun n => s!"{id}:v:{n}"))]
    | .property r =>
      let axioms ← match r.lean with
        | some n => axiomsOf n
        | none => pure []
      properties := properties.push <| Json.mkObj [("id", s!"{id}:p{properties.size + 1}"),
        ("statement", r.statement), ("status", toJson r.status), ("axioms", toJson axioms),
        ("lean", toJson (r.lean.map toString))]
  return (variants, clauses, properties)

/-- elaborate `#rtp_entries`: one line per record, its spec id `rtp:<declaration>` -/
@[command_elab rtpEntries] def elabEntries : CommandElab
  | `(#rtp_entries $d) => do
    let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
    let (v, c, p) ← liftTermElabM <| records s!"rtp:{decl}" (entries (← getEnv) decl)
    logInfoAt d ("\n".intercalate ((v ++ c ++ p).toList.map (·.compress)))
  | _ => throwUnsupportedSyntax

end RunThePaper.Artifact
