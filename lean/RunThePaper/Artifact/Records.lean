import Lean.Data.Json
import Lean.Expr

/-!
# Records

What a spec declares next to its definition: its variants, its clauses traced to the paper, its
properties, its paper's reading of every variant, the inputs its vectors use and the map of its
sub-computations to its clauses. The fields mirror
the contract's `Variant`, `Clause` and `Property`; values and statements are kept as Lean terms,
and ids, encodings, statements and axioms are computed from them when the spec is exported.
-/

namespace RunThePaper.Artifact

/-- how the paper bears on a clause -/
inductive Evidence where
  | paper_supported | inferred | ambiguous | unresolved | delegated
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson, Inhabited

/-- what kind of statement of the paper a clause realizes -/
inductive ClauseKind where
  | definition | equation | constraint | step | hyperparameter
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson, Inhabited

/-- why a choice is a variant -/
inductive VariantReason where
  | ambiguous | stated | implementation
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson, Inhabited

/-- where a property stands -/
inductive PropertyStatus where
  | proved | stated | refuted
  deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson, Inhabited

/-- a choice the definition takes as a field of its variants structure -/
structure VariantRecord where
  /-- the field of the variants structure -/
  name : String
  /-- the readings, each a value of the field -/
  options : List Lean.Expr
  /-- why the choice is a variant -/
  reason : VariantReason
  deriving Repr, BEq, Inhabited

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
  /-- the definition that realizes it -/
  lean : Option Lean.Name
  /-- the variants that record its choices -/
  variants : List String
  deriving Repr, BEq, Inhabited

/-- a statement about the definition, with the theorem that settles it -/
structure PropertyRecord where
  /-- where it stands -/
  status : PropertyStatus
  /-- the theorem that settles it, for a proved or refuted property -/
  lean : Option Lean.Name
  /-- the statement of a stated property; a theorem's is its type -/
  statement : Option Lean.Expr
  deriving Repr, BEq, Inhabited

/-- one record of a declaration -/
inductive Entry where
  | variant (r : VariantRecord)
  | clause (r : ClauseRecord)
  | property (r : PropertyRecord)
  /-- the value of the variants structure that is the paper's reading of every variant -/
  | paper (value : Lean.Name)
  /-- the declaration that gives the definition's grid and singular inputs -/
  | inputs (value : Lean.Name)
  /-- the declaration that maps the definition's sub-computations to its clauses -/
  | clauseMap (value : Lean.Name)
  deriving Repr, BEq, Inhabited

end RunThePaper.Artifact
