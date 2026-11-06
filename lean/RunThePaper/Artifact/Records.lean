import Lean.Data.Json

/-!
# Records

What a spec declares next to its definition: its variants, its clauses traced to the paper and
its properties. The fields mirror the contract's `Variant`, `Clause` and `Property`; ids and
axioms are assigned when the spec is exported.
-/

namespace RunThePaper.Artifact

/-- how the paper bears on a clause -/
inductive Evidence where
  | paper_supported | inferred | ambiguous | unresolved | delegated
  deriving Repr, DecidableEq, Lean.ToJson, Inhabited

/-- what kind of statement of the paper a clause realizes -/
inductive ClauseKind where
  | definition | equation | constraint | step | hyperparameter
  deriving Repr, DecidableEq, Lean.ToJson, Inhabited

/-- why a choice is a variant -/
inductive VariantReason where
  | ambiguous | stated | implementation
  deriving Repr, DecidableEq, Lean.ToJson, Inhabited

/-- where a property stands -/
inductive PropertyStatus where
  | proved | stated | refuted
  deriving Repr, DecidableEq, Lean.ToJson, Inhabited

/-- a choice the definition takes as a field of its variants structure -/
structure VariantRecord where
  /-- the field of the variants structure -/
  name : String
  /-- the readings, as the spec names them -/
  options : List String
  /-- the reading the paper states, if it states one -/
  default : Option String
  /-- why the choice is a variant -/
  reason : VariantReason
  deriving Repr, DecidableEq, Inhabited

/-- one statement of the paper the definition realizes -/
structure ClauseRecord where
  /-- what kind of statement it is -/
  kind : ClauseKind
  /-- the statement, in a line -/
  text : String
  /-- where the paper states it -/
  locator : String
  /-- the SHA-256 of the quoted passage -/
  quoteHash : String
  /-- how the paper bears on it -/
  evidence : Evidence
  /-- the term that realizes it, as written -/
  lean : Option String
  /-- the variants that record its choices -/
  variants : List String
  deriving Repr, DecidableEq, Inhabited

/-- a statement about the definition, with the theorem that settles it -/
structure PropertyRecord where
  /-- the statement, in words -/
  statement : String
  /-- where it stands -/
  status : PropertyStatus
  /-- the theorem that settles it -/
  lean : Option Lean.Name
  deriving Repr, DecidableEq, Inhabited

/-- one record of a declaration -/
inductive Entry where
  | variant (r : VariantRecord)
  | clause (r : ClauseRecord)
  | property (r : PropertyRecord)
  deriving Repr, DecidableEq, Inhabited

end RunThePaper.Artifact
