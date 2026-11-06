import Lean.Elab.Command
import NN.Tensor
import RunThePaper.Artifact.Extension
import RunThePaper.Artifact.Sha256

/-!
# The `rtp_*` commands

Each command elaborates every argument before it records anything: the declaration must exist and
be a definition over tensors; a variant must be a field of the structure the definition takes; a
clause's variants must be declared, its `lean` term must elaborate and its quote is stored only as
its SHA-256; a proved or refuted property must name a proof whose statement mentions the
definition or a definition of its module it uses. `#rtp_entries` prints a declaration's records, with the ids the exporter gives them,
so a check module can pin them under `#guard_msgs`.

```
rtp_variant grpoLoss stdNorm (options := ["false", "true"]) (reason := ambiguous) (default := "true")
rtp_clause grpoLoss "advantage" (kind := equation) (source := "eq. 3") (quote := "...")
  (evidence := ambiguous) (variants := [stdNorm]) => grpoAdvantage
rtp_property grpoLoss "the clipped ratio lies in the clip interval" (status := proved)
  (lean := clip_bounds)
#rtp_entries grpoLoss
```
-/

open Lean Elab Command Meta

namespace RunThePaper.Artifact

/-- record a variant: a field of the structure the definition takes, with its readings -/
syntax (name := rtpVariant) "rtp_variant " ident ident " (" &"options" " := " "[" str,+ "]" ")"
  " (" &"reason" " := " ident ")" (" (" &"default" " := " str ")")? : command

/-- record a clause: a statement of the paper the definition realizes -/
syntax (name := rtpClause) "rtp_clause " ident str " (" &"kind" " := " ident ")"
  " (" &"source" " := " str ")" " (" &"quote" " := " str ")" " (" &"evidence" " := " ident ")"
  (" (" &"variants" " := " "[" ident,* "]" ")")? (" => " term)? : command

/-- record a property of the definition and the theorem that settles it -/
syntax (name := rtpProperty) "rtp_property " ident str " (" &"status" " := " ident ")"
  (" (" &"lean" " := " ident ")")? : command

/-- print the records of a definition, with their ids -/
syntax (name := rtpEntries) "#rtp_entries " ident : command

/-- the constructor of an enumeration a name spells, from its constructors and their names -/
def choose {α : Type} (what : String) (options : List (String × α)) (id : Ident) :
    CommandElabM α :=
  match options.lookup id.getId.toString with
  | some a => pure a
  | none => throwErrorAt id "{what} is one of {", ".intercalate (options.map (·.1))}"

/-- the evidence statuses, by name -/
def evidences : List (String × Evidence) := [("paper_supported", .paper_supported),
  ("inferred", .inferred), ("ambiguous", .ambiguous), ("unresolved", .unresolved),
  ("delegated", .delegated)]

/-- the clause kinds, by name -/
def kinds : List (String × ClauseKind) := [("definition", .definition), ("equation", .equation),
  ("constraint", .constraint), ("step", .step), ("hyperparameter", .hyperparameter)]

/-- the variant reasons, by name -/
def reasons : List (String × VariantReason) :=
  [("ambiguous", .ambiguous), ("stated", .stated), ("implementation", .implementation)]

/-- the property statuses, by name -/
def statuses : List (String × PropertyStatus) :=
  [("proved", .proved), ("stated", .stated), ("refuted", .refuted)]

/-- the definition a name resolves to, refused unless some argument or its value is a tensor -/
def definition (id : Ident) : CommandElabM Name := do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some (.defnInfo info) := (← getEnv).find? decl
    | throwErrorAt id "{decl} is not a definition"
  let tensor ← liftTermElabM <| forallTelescopeReducing info.type fun xs out => do
    let types ← xs.mapM fun x => inferType x
    return (types.push out).any (·.getAppFn.isConstOf ``TorchLean.Tensor)
  unless tensor do
    throwErrorAt id "{decl} is not a definition over tensors: neither an argument nor its value is a tensor"
  return decl

/-- the fields of the structures the definition takes as explicit arguments -/
def variantFields (decl : Name) : CommandElabM (List Name) := do
  let some info := (← getEnv).find? decl | return []
  liftTermElabM <| forallTelescopeReducing info.type fun xs _ => do
    let mut fields := []
    for x in xs do
      if (← x.fvarId!.getBinderInfo).isExplicit then
        if let .const s _ := (← whnf (← inferType x)).getAppFn then
          if isStructure (← getEnv) s then
            fields := fields ++ (getStructureFields (← getEnv) s).toList
    return fields

/-- the definition and the definitions of its module its value uses, directly or through others -/
def parts (decl : Name) : CoreM NameSet := do
  let env ← getEnv
  let home := env.getModuleIdxFor? decl
  let mut seen : NameSet := {}
  let mut todo := #[decl]
  for _ in [0:env.constants.fold (fun n _ _ => n + 1) 1] do  -- each constant is visited once
    let some n := todo.back? | break
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if let some (.defnInfo i) := env.find? n then
        todo := todo ++ (i.value.getUsedConstants.filter (env.getModuleIdxFor? · == home))
  return seen

/-- the names of the variants already declared for a declaration -/
def declaredVariants (decl : Name) : CommandElabM (List String) := do
  return (entries (← getEnv) decl).toList.filterMap fun
    | .variant r => some r.name
    | _ => none

/-- elaborate `rtp_variant` -/
@[command_elab rtpVariant] def elabVariant : CommandElab
  | `(rtp_variant $d $field (options := [$opts,*]) (reason := $r) $[(default := $dflt)]?) => do
    let decl ← definition d
    unless (← variantFields decl).contains field.getId do
      throwErrorAt field "{field.getId} is not a field of a structure {decl} takes"
    if (← declaredVariants decl).contains field.getId.toString then
      throwErrorAt field "variant {field.getId} of {decl} is already declared"
    let options := opts.getElems.toList.map (·.getString)
    unless options.length ≥ 2 && options.eraseDups.length == options.length do
      throwErrorAt d "a variant has at least two distinct options"
    let default := dflt.map (·.getString)
    if let some x := default then
      unless options.contains x do throwErrorAt d "the default {x} is not an option"
    let reason ← choose "a reason" reasons r
    modifyEnv (addRecord · decl (.variant { name := field.getId.toString, options, default, reason }))
  | _ => throwUnsupportedSyntax

/-- elaborate `rtp_clause` -/
@[command_elab rtpClause] def elabClause : CommandElab
  | `(rtp_clause $d $text (kind := $k) (source := $src) (quote := $q) (evidence := $e)
      $[(variants := [$vs,*])]? $[=> $t]?) => do
    let decl ← definition d
    let kind ← choose "a kind" kinds k
    let evidence ← choose "an evidence status" evidences e
    let variants := (vs.map (·.getElems.toList)).getD [] |>.map (·.getId.toString)
    let declared ← declaredVariants decl
    for v in variants do
      unless declared.contains v do throwErrorAt d "variant {v} of {decl} is not declared"
    if (evidence == .ambiguous || evidence == .inferred) && variants.isEmpty then
      throwErrorAt e "an {e.getId} clause names the variant that records the choice"
    if evidence == .unresolved && t.isSome then
      throwErrorAt e "an unresolved clause has no lean realization"
    let lean ← t.mapM fun t => do
      liftTermElabM <| Term.withoutErrToSorry do
        let _ ← Term.elabTerm t none
        Term.synthesizeSyntheticMVarsNoPostponing
      return toString (← liftCoreM <| PrettyPrinter.ppTerm ⟨t⟩)
    let r : ClauseRecord := ⟨kind, text.getString, src.getString, Sha256.digest q.getString,
      evidence, lean, variants⟩
    modifyEnv (addRecord · decl (.clause r))
  | _ => throwUnsupportedSyntax

/-- elaborate `rtp_property` -/
@[command_elab rtpProperty] def elabProperty : CommandElab
  | `(rtp_property $d $stmt (status := $s) $[(lean := $proof)]?) => do
    let decl ← definition d
    let status ← choose "a status" statuses s
    let lean ← proof.mapM fun proof => do
      let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo proof
      let info ← getConstInfo n
      unless ← liftTermElabM (isProp info.type) do throwErrorAt proof "{n} proves no proposition"
      let own ← liftCoreM (parts decl)
      unless info.type.getUsedConstants.any own.contains do
        throwErrorAt proof "the statement of {n} mentions neither {decl} nor a definition it uses"
      return n
    match status, lean with
    | .stated, some _ => throwErrorAt s "a stated property names no theorem"
    | .proved, none | .refuted, none => throwErrorAt s "a {s.getId} property names its theorem"
    | _, _ => pure ()
    modifyEnv (addRecord · decl (.property { statement := stmt.getString, status, lean }))
  | _ => throwUnsupportedSyntax

/-- one line per record, with the id the exporter gives it and each value as JSON -/
def describe (es : Array Entry) : List String := Id.run do
  let j {α : Type} [ToJson α] (a : α) := (toJson a).compress
  let mut out := []
  let mut c := 0
  let mut p := 0
  for e in es do
    match e with
    | .variant r =>
      out := out ++ [s!"v:{r.name} options {j r.options}, default {j r.default}, reason {j r.reason}"]
    | .clause r =>
      c := c + 1
      out := out ++ [s!"c{c} {j r.kind} {j r.text}, source {j r.locator}, quote {r.quoteHash}, \
        evidence {j r.evidence}, variants {j r.variants}, lean {j r.lean}"]
    | .property r =>
      p := p + 1
      out := out ++ [s!"p{p} {j r.status} {j r.statement}, lean {j r.lean}"]
  return out

/-- elaborate `#rtp_entries` -/
@[command_elab rtpEntries] def elabEntries : CommandElab
  | `(#rtp_entries $d) => do
    let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
    logInfoAt d ("\n".intercalate (describe (entries (← getEnv) decl)))
  | _ => throwUnsupportedSyntax

end RunThePaper.Artifact
