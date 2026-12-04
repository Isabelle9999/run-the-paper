import Lean.Elab.Command
import Lean.Meta.Reduce
import Lean.Util.CollectAxioms
import RunThePaper.Artifact.Extension
import RunThePaper.Artifact.Sha256

/-!
# The `rtp_*` commands

Each command elaborates its arguments and records them against a definition of the module it runs
in. Every record is checked against the environment when it is added, and every record of the
spec's module again when the spec is exported (`records`), so a record no command added is held to
the same rules. A definition's signature exports: every explicit argument a tensor or its one
structure of variants, every other argument a type, a `Context` instance over the types or a
dimension of a tensor, and the value a tensor. A variant is a field of that structure; its options are at least
two distinct values of the field's type, distinct as the artifact encodes them, and its default is
that field of the value `rtp_defaults` names, the paper's reading of every variant. A clause names
declared variants, quotes the paper only by the SHA-256 of the quote, a quote that a paper-supported
or ambiguous clause cannot leave blank, and names as its realization the definition or a definition
of its module the definition uses. A delegated clause names the definition that realizes the
function it delegates, and no variant. A proved or refuted property
names a theorem whose statement mentions one of those, a refuted one a negation; a stated property
gives its statement, a proposition that does. The artifact's statement is the proposition as Lean
prints it, for a refuted property the one its theorem negates. The inputs of a definition's vectors
are a safe definition of its module whose type is `RunThePaper.Vectors.Inputs` and whose value
uses the definition, directly or through definitions of the module, declared once; that it uses
it is all the record checks, not that it evaluates nothing else. The clause map of a definition is
a safe definition of its module whose type is `RunThePaper.Conform.ClauseMap`, declared once, after
every clause it names, that its own check passes: no clause twice, each entry after the entries it
consumes. The exporter skips both records, as the spec's artifact holds neither.
`#rtp_entries` prints a declaration's records as the exporter writes them, with
`rtp:<declaration>` for the spec id, so a check module can pin them under `#guard_msgs`.

```
rtp_variant grpoObjective stdNorm (options := [false, true]) (reason := implementation)
rtp_defaults grpoObjective paper
rtp_vectors_inputs grpoObjective vectors
rtp_clause grpoObjective "advantage" (kind := equation) (source := "eq. 3") (quote := "...")
  (evidence := ambiguous) (variants := [stdNorm]) (lean := advantage)
rtp_property grpoObjective (status := proved) (lean := clip_bounds)
rtp_clause_map grpoObjective clauses
#rtp_entries grpoObjective
```
-/

open Lean Elab Command Meta

namespace RunThePaper.Artifact

/-- record a variant: a field of the definition's structure of variants, with its readings -/
syntax (name := rtpVariant) "rtp_variant " ident ident " (" &"options" " := " "[" term,+ "]" ")"
  " (" &"reason" " := " ident ")" : command

/-- record the value of the variants structure that is the paper's reading of every variant -/
syntax (name := rtpDefaults) "rtp_defaults " ident ident : command

/-- record the declaration that gives the definition's grid and singular inputs -/
syntax (name := rtpVectorsInputs) "rtp_vectors_inputs " ident ident : command

/-- record the declaration that maps the definition's sub-computations to its clauses -/
syntax (name := rtpClauseMap) "rtp_clause_map " ident ident : command

/-- record a clause: a statement of the paper the definition realizes -/
syntax (name := rtpClause) "rtp_clause " ident str " (" &"kind" " := " ident ")"
  " (" &"source" " := " str ")" " (" &"quote" " := " str ")" " (" &"evidence" " := " ident ")"
  (atomic(" (" &"variants") " := " "[" ident,* "]" ")")? (" (" &"lean" " := " ident ")")? : command

/-- record a property of the definition: the theorem that settles it, or its statement -/
syntax (name := rtpProperty) "rtp_property " ident " (" &"status" " := " ident ")"
  (atomic(" (" &"lean") " := " ident ")")? (" (" &"statement" " := " term ")")? : command

/-- print the records of a definition, as the exporter writes them -/
syntax (name := rtpEntries) "#rtp_entries " ident : command

/-- the tensor type, named without importing its library -/
def tensorName : Name := `TorchLean.Tensor

/-- the class of a tensor's scalars, the one class a definition's instances may have -/
def contextName : Name := `Context

/-- the type of a definition's grid and singular inputs, named without importing its module -/
def inputsName : Name := `RunThePaper.Vectors.Inputs

/-- the type of a definition's clause map, named without importing its module -/
def clauseMapName : Name := `RunThePaper.Conform.ClauseMap

/-- the clause numbers of a clause map, named without importing its module -/
def clausesName : Name := `RunThePaper.Conform.ClauseMap.clauses

/-- the check of a clause map, named without importing its module -/
def checkName : Name := `RunThePaper.Conform.ClauseMap.check

/-- the constructor of an enumeration a name spells -/
def choose {α : Type} [FromJson α] (what : String) (id : Ident) : CommandElabM α :=
  match fromJson? (Json.str id.getId.toString) with
  | .ok a => pure a
  | .error _ => throwErrorAt id "{id.getId} is not {what}"

/-- the contract's name of an enumeration's constructor -/
def spelled {α : Type} [ToJson α] (a : α) : String :=
  match toJson a with
  | .str s => s
  | j => j.compress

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
is a tensor, an input, or the one structure of variants; every other argument is a type, a
`Context` instance on types, or a natural number some tensor's shape uses; the value, named `out`,
is a tensor -/
def signature (decl : Name) : MetaM (Json × Option Name) := do
  forallTelescopeReducing (← getConstInfo decl).type fun xs out => do
    let mut inputs := #[]
    let mut variants := none
    let mut tensors := #[out]
    let mut dims := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      unless d.binderInfo.isExplicit do
        let t ← whnf d.type
        if t.isSort then continue
        let types ← (collectFVars {} d.type).fvarIds.allM fun f => return (← whnf (← f.getType)).isSort
        let tensor := (d.type.find? (·.isConstOf tensorName)).isSome
        if d.binderInfo.isInstImplicit && d.type.hasFVar && types && !tensor then
          unless d.type.getAppFn.isConstOf contextName do
            throwError "argument {d.userName.eraseMacroScopes} of {decl} is an instance of a class other than {contextName}"
          continue
        if t.isConstOf ``Nat then
          dims := dims.push d
          continue
        throwError "argument {d.userName.eraseMacroScopes} of {decl} is neither a type, an instance over types nor a dimension"
      if let some s ← tensorShape? d.type then
        if d.userName.hasMacroScopes then throwError "a tensor argument of {decl} has no name"
        inputs := inputs.push <| Json.mkObj [("name", d.userName.toString), ("shape", s),
          ("role", "input")]
        tensors := tensors.push d.type
        continue
      if let .const s [] ← whnf d.type then
        if isStructure (← getEnv) s && variants.isNone then
          variants := some s
          continue
      throwError "argument {d.userName} of {decl} is neither a tensor nor its one structure of variants"
    for d in dims do
      unless tensors.any (·.containsFVar d.fvarId) do
        throwError "argument {d.userName} of {decl} is a dimension of no tensor"
      if (dims.filter (·.userName == d.userName)).size > 1 then
        throwError "two dimensions of {decl} are named {d.userName}"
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

/-- a closed Boolean, natural number or rational, as the artifact writes it: `true` or `false`,
`n`, or `n/d` in lowest terms -/
def scalar (t e : Expr) : MetaM (Option String) := do
  if t.isConstOf ``Bool then
    let e ← whnf e
    return if e.isConstOf ``Bool.true then some "true"
      else if e.isConstOf ``Bool.false then some "false" else none
  if t.isConstOf ``Nat then
    return (← (evalNat (← withTransparency .all (reduce e))).run).map toString
  if t.isConstOf ``Rat then
    let some d ← (evalNat (← withTransparency .all (reduce (mkApp (mkConst ``Rat.den) e)))).run
      | return none
    let n ← withTransparency .all (reduce (mkApp (mkConst ``Rat.num) e))
    let n ← match_expr n with
      | Int.ofNat k => pure ((← (evalNat k).run).map Int.ofNat)
      | Int.negSucc k => pure ((← (evalNat k).run).map Int.negSucc)
      | _ => pure none
    return n.map fun n => if d == 1 then toString n else s!"{n}/{d}"
  return none

/-- a closed string as its text, read back through its UTF-8 bytes -/
def text (s : Expr) : MetaM (Option String) := do
  let bytes ← mkAppM ``ByteArray.toList #[← mkAppM ``String.toUTF8 #[s]]
  let some (_, bs) := (← withTransparency .all (reduce (← mkAppM ``List.map
    #[mkConst ``UInt8.toNat, bytes]))).listLit? | return none
  let mut out := ByteArray.empty
  for b in bs do
    let some k ← (evalNat b).run | return none
    out := out.push k.toUInt8
  return String.fromUTF8? out

/-- a closed value of a type as the artifact writes it: a Boolean, natural number or rational, or
an option of one, `none` or its value's -/
def encode (t e : Expr) : MetaM String := do
  if e.hasSorry || e.hasExprMVar || e.hasFVar || !(← isDefEq (← inferType e) t) then
    throwError "{e} is not a closed value of {t}"
  Meta.check e
  let s ← if t.isAppOfArity ``Option 1 then do
      let w ← whnf e
      if w.isAppOfArity ``Option.none 1 then pure (some "none")
      else if w.isAppOfArity ``Option.some 2 then scalar t.appArg! w.appArg!
      else pure none
    else scalar t e
  let some s := s | throwError "{e} has no encoding as a value of {t}"
  return s

/-- the definition and the definitions of its module its value uses, directly or through others -/
def parts (decl : Name) : CoreM NameSet := do
  let env ← getEnv
  let home := env.getModuleIdxFor? decl
  let mut seen : NameSet := {}
  let mut todo := #[decl]
  for _ in [0:env.constants.fold (fun n _ _ => n + 1) 1] do  -- bounded
    let some n := todo.back? | break
    todo := todo.pop
    if let some (.defnInfo i) := env.find? n then
      unless seen.contains n do
        seen := seen.insert n
        todo := todo ++ (i.value.getUsedConstants.filter (env.getModuleIdxFor? · == home))
  return seen

/-- a character that shows nothing: white space as Unicode defines it, or a zero-width character -/
def blank (c : Char) : Bool :=
  c.isWhitespace || (0x2000 ≤ c.toNat && c.toNat ≤ 0x200D) ||
    [0x0B, 0x0C, 0x85, 0xA0, 0x1680, 0x2028, 0x2029, 0x202F, 0x205F, 0x2060, 0x3000, 0xFEFF].contains
      c.toNat

/-- the names of the variants among a declaration's records -/
def variantNames (es : Array Entry) : List String :=
  es.toList.filterMap fun
    | .variant r => some r.name
    | _ => none

/-- a proposition as Lean prints it, every name in full and every numeral with its type, refused
unless the text parses and elaborates back to the proposition itself -/
def printed (p : Expr) : MetaM String := do
  let opts := ({} : Options).setBool `pp.fullNames true |>.setBool `pp.numericTypes true
  let s := (← withOptions (fun _ => opts) (PrettyPrinter.ppExpr p)).pretty 100000
  let back ← match Parser.runParserCategory (← getEnv) `term s with
    | .ok stx => withoutModifyingState <|
        (do instantiateMVars (← Term.elabTermAndSynthesize stx none) : TermElabM Expr).run'
    | .error _ => pure (mkConst `none)
  unless back.eqv p do throwError "the statement does not print as itself: {s}"
  return s

/-- refuse a proposition that is not closed and well typed, does not print as itself, or mentions
neither the definition nor its parts -/
def mentions (decl : Name) (what : MessageData) (p : Expr) : MetaM Unit := do
  if p.hasSorry || p.hasExprMVar || p.hasFVar then throwError "{what} is not a closed proposition"
  Meta.check p
  unless p.getUsedConstants.any (← parts decl).contains do
    throwError "{what} mentions neither {decl} nor a definition it uses"
  discard <| printed p

/-- check one record of a definition against the environment, given the records before it -/
def check (decl : Name) (before : Array Entry) : Entry → MetaM Unit
  | .variant r => do
    let some (_, t) := (← fields decl).find? (·.1.toString == r.name)
      | throwError "{r.name} is not a field of the variants of {decl}"
    if (variantNames before).contains r.name then
      throwError "variant {r.name} of {decl} is already declared"
    let os ← r.options.mapM (encode t)
    unless os.length ≥ 2 && os.eraseDups.length == os.length do
      throwError "a variant has at least two distinct options"
  | .paper n => do
    if before.any (· matches .paper _) then
      throwError "the paper's reading of the variants of {decl} is already declared"
    let some s := (← signature decl).2 | throwError "{decl} has no structure of variants"
    let some (.defnInfo i) := (← getEnv).find? n | throwError "{n} is not a definition"
    unless i.safety == .safe do throwError "{n} is not a safe definition"
    unless ← isDefEq i.type (.const s []) do throwError "{n} is not a value of {s}"
  | .inputs n => do
    if before.any (· matches .inputs _) then
      throwError "the inputs of the vectors of {decl} are already declared"
    let some (.defnInfo i) := (← getEnv).find? n | throwError "{n} is not a definition"
    unless i.safety == .safe do throwError "{n} is not a safe definition"
    unless (← getEnv).getModuleIdxFor? n == (← getEnv).getModuleIdxFor? decl do
      throwError "{n} is not declared in the module of {decl}"
    unless i.type.getAppFn.isConstOf inputsName do
      throwError "{n} is not a value of {inputsName}"
    unless (← parts n).contains decl do throwError "{n} does not evaluate {decl}"
  | .clauseMap n => do
    if before.any (· matches .clauseMap _) then
      throwError "the clause map of {decl} is already declared"
    let some (.defnInfo i) := (← getEnv).find? n | throwError "{n} is not a definition"
    unless i.safety == .safe do throwError "{n} is not a safe definition"
    unless (← getEnv).getModuleIdxFor? n == (← getEnv).getModuleIdxFor? decl do
      throwError "{n} is not declared in the module of {decl}"
    unless i.type.getAppFn.isConstOf clauseMapName do
      throwError "{n} is not a value of {clauseMapName}"
    let e ← withTransparency .all (reduce (mkApp (mkConst clausesName) (mkConst n)))
    let some (_, ks) := e.listLit? | throwError "the clauses of {n} are not a list of numerals"
    let count := (before.filter (· matches .clause _)).size
    for k in ks do
      let some k ← (evalNat k).run | throwError "the clause {k} of {n} is not a numeral"
      unless 1 ≤ k && k ≤ count do throwError "clause {k} of {decl} is not declared before its map"
    let r ← withTransparency .all (whnf (mkApp (mkConst checkName) (mkConst n)))
    if r.isAppOfArity ``Except.error 3 then
      throwError "{(← text r.appArg!).getD s!"{n} fails its check"}"
    unless r.isAppOfArity ``Except.ok 3 do throwError "the check of {n} does not reduce"
  | .clause r => do
    for v in r.variants do
      unless (variantNames before).contains v do throwError "variant {v} of {decl} is not declared"
    unless r.variants.eraseDups.length == r.variants.length do
      throwError "a clause names each variant once"
    if (r.evidence == .ambiguous || r.evidence == .inferred) && r.variants.isEmpty then
      throwError "an {spelled r.evidence} clause names the variant that records the choice"
    if (r.evidence == .paper_supported || r.evidence == .ambiguous) && r.quoteHash == Sha256.digest "" then
      throwError "{spelled r.evidence} clauses quote the paper"
    if r.evidence == .unresolved && r.lean.isSome then
      throwError "an unresolved clause has no lean realization"
    if r.evidence == .delegated && (r.lean.isNone || !r.variants.isEmpty) then
      throwError "a delegated clause names the definition of the function it delegates and no variant"
    if let some n := r.lean then
      unless (← parts decl).contains n do
        throwError "{n} is neither {decl} nor a definition of its module it uses"
    unless r.quoteHash.length == 64 && r.quoteHash.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') do
      throwError "the quote hash is not a SHA-256 in hex"
    if before.contains (.clause r) then throwError "this record of {decl} is already declared"
  | .property r => do
    match r.status, r.lean, r.statement with
    | .stated, none, some p =>
      unless (← whnf (← inferType p)).isProp do throwError "the statement is not a proposition"
      mentions decl "the statement" p
    | .stated, _, _ => throwError "a stated property gives its statement and names no theorem"
    | s, some n, none =>
      let info ← getConstInfo n
      unless info.isTheorem do throwError "{n} is not a theorem"
      mentions decl m!"the statement of {n}" info.type
      if s == .refuted && !info.type.isAppOfArity ``Not 1 then
        throwError "the statement of {n} is not a negation"
    | s, _, _ => throwError "a {spelled s} property names its theorem and gives no statement"
    if before.contains (.property r) then throwError "this record of {decl} is already declared"

/-- the axioms a constant depends on, sorted -/
def axiomsOf (n : Name) : MetaM (List String) := do
  return ((← collectAxioms n).toList.map toString).mergeSort

/-- a declaration's variants, clauses and properties as the artifact of a spec id writes them,
each record checked against the environment and the records before it -/
def records (decl : Name) (id : String) (es : Array Entry) :
    MetaM (Array Json × Array Json × Array Json) := do
  let fs ← fields decl
  let paper := es.findSome? fun
    | .paper n => some n
    | _ => none
  let mut variants := #[]
  let mut clauses := #[]
  let mut properties := #[]
  for i in [0:es.size] do
    check decl (es.extract 0 i) es[i]!
    match es[i]! with
    | .variant r =>
      let some (f, t) := fs.find? (·.1.toString == r.name) | throwError "{r.name} is not a field"
      let options ← r.options.mapM (encode t)
      let default ← paper.mapM fun p => do encode t (← mkProjection (mkConst p) f)
      if let some d := default then
        unless options.contains d do throwError "the paper's reading {d} of {r.name} is not an option"
      variants := variants.push <| Json.mkObj [("id", s!"{id}:v:{r.name}"),
        ("options", toJson options), ("default", toJson default), ("reason", toJson r.reason)]
    | .clause r =>
      clauses := clauses.push <| Json.mkObj [("id", s!"{id}:c{clauses.size + 1}"),
        ("kind", toJson r.kind), ("text", r.text),
        ("source", Json.mkObj [("locator", r.locator), ("quoteHash", r.quoteHash)]),
        ("evidence", toJson r.evidence), ("lean", toJson (r.lean.map toString)),
        ("variants", toJson (r.variants.map fun n => s!"{id}:v:{n}"))]
    | .property r =>
      let (statement, axioms) ← match r.lean, r.statement with
        | some n, _ =>
          let t := (← getConstInfo n).type
          pure (← printed (if r.status == .refuted then t.appArg! else t), ← axiomsOf n)
        | none, some p => pure (← printed p, [])
        | none, none => throwError "a property has neither a theorem nor a statement"
      properties := properties.push <| Json.mkObj [("id", s!"{id}:p{properties.size + 1}"),
        ("statement", statement), ("status", toJson r.status), ("axioms", toJson axioms),
        ("lean", toJson (r.lean.map toString))]
    | .paper _ | .inputs _ | .clauseMap _ => pure ()
  return (variants, clauses, properties)

/-- the records of a declaration, from the module that declares it -/
def declared (env : Environment) (decl : Name) : Array Entry :=
  match env.getModuleIdxFor? decl with
  | some m => moduleEntries env m decl
  | none => entries env decl

/-- the definition a name resolves to: a definition of this module whose signature exports -/
def definition (id : Ident) : CommandElabM Name := do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let some (.defnInfo _) := (← getEnv).find? decl | throwErrorAt id "{decl} is not a definition"
  if ((← getEnv).getModuleIdxFor? decl).isSome then
    throwErrorAt id "{decl} is declared in another module"
  let _ ← withRef id <| liftTermElabM (signature decl)
  return decl

/-- a term of a type, elaborated with no error, sorry or hole -/
def term (t : Expr) (stx : Term) : CommandElabM Expr :=
  liftTermElabM <| Term.withoutErrToSorry do
    let e ← instantiateMVars (← Term.elabTermEnsuringType stx t <* Term.synthesizeSyntheticMVarsNoPostponing)
    if e.hasSorry || e.hasExprMVar then throwErrorAt stx "{stx} is not a value of {t}"
    return e

/-- check a record against the declaration's records so far, then add it -/
def add (d : Ident) (decl : Name) (r : Entry) : CommandElabM Unit := do
  withRef d <| liftTermElabM (check decl (entries (← getEnv) decl) r)
  modifyEnv (addRecord · decl r)

/-- elaborate `rtp_variant` -/
@[command_elab rtpVariant] def elabVariant : CommandElab
  | `(rtp_variant $d $field (options := [$opts,*]) (reason := $r)) => do
    let decl ← definition d
    let some (_, t) := (← liftTermElabM (fields decl)).find? (·.1 == field.getId)
      | throwErrorAt field "{field.getId} is not a field of the variants of {decl}"
    let options ← opts.getElems.toList.mapM (term t)
    let reason ← choose "a reason" r
    add d decl (.variant { name := field.getId.toString, options, reason })
  | _ => throwUnsupportedSyntax

/-- elaborate `rtp_defaults` -/
@[command_elab rtpDefaults] def elabDefaults : CommandElab
  | `(rtp_defaults $d $v) => do
    let decl ← definition d
    add d decl (.paper (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo v))
  | _ => throwUnsupportedSyntax

/-- elaborate `rtp_vectors_inputs` -/
@[command_elab rtpVectorsInputs] def elabVectorsInputs : CommandElab
  | `(rtp_vectors_inputs $d $v) => do
    let decl ← definition d
    add d decl (.inputs (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo v))
  | _ => throwUnsupportedSyntax

/-- elaborate `rtp_clause_map` -/
@[command_elab rtpClauseMap] def elabClauseMap : CommandElab
  | `(rtp_clause_map $d $v) => do
    let decl ← definition d
    add d decl (.clauseMap (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo v))
  | _ => throwUnsupportedSyntax

/-- elaborate `rtp_clause` -/
@[command_elab rtpClause] def elabClause : CommandElab
  | `(rtp_clause $d $text (kind := $k) (source := $src) (quote := $q) (evidence := $e)
      $[(variants := [$vs,*])]? $[(lean := $l)]?) => do
    let decl ← definition d
    let kind ← choose "a kind" k
    let evidence ← choose "an evidence status" e
    let variants := (vs.map (·.getElems.toList)).getD [] |>.map (·.getId.toString)
    let lean ← l.mapM fun l => liftCoreM <| realizeGlobalConstNoOverloadWithInfo l
    if (evidence == .paper_supported || evidence == .ambiguous) && q.getString.all blank then
      throwError "{spelled evidence} clauses quote the paper"
    add d decl (.clause ⟨kind, text.getString, src.getString, Sha256.digest q.getString, evidence,
      lean, variants⟩)
  | _ => throwUnsupportedSyntax

/-- elaborate `rtp_property` -/
@[command_elab rtpProperty] def elabProperty : CommandElab
  | `(rtp_property $d (status := $s) $[(lean := $proof)]? $[(statement := $p)]?) => do
    let decl ← definition d
    let status ← choose "a status" s
    let lean ← proof.mapM fun proof => liftCoreM <| realizeGlobalConstNoOverloadWithInfo proof
    let statement ← p.mapM (term (mkSort .zero))
    add d decl (.property { status, lean, statement })
  | _ => throwUnsupportedSyntax

/-- elaborate `#rtp_entries`: one line per record, its spec id `rtp:<declaration>` -/
@[command_elab rtpEntries] def elabEntries : CommandElab
  | `(#rtp_entries $d) => do
    let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
    let (v, c, p) ← liftTermElabM <| records decl s!"rtp:{decl}" (declared (← getEnv) decl)
    logInfoAt d ("\n".intercalate ((v ++ c ++ p).toList.map (·.compress)))
  | _ => throwUnsupportedSyntax

end RunThePaper.Artifact
