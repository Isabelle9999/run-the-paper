import RunThePaper.Vectors.Grid

/-!
# Clause maps

What a spec declares next to its definition so that a separation can be traced to a clause: one
entry per sub-computation, in an order where each entry comes after the entries it consumes. An
entry names its clause by its number `k` in `rtp:<spec>:c<k>` and gives a probe, a function of the
type of `Inputs.eval` that computes that sub-computation's tensor on one case at an assignment of
the variants, or an error where the assignment computes no such thing. `rtp_clause_map` records
the map against the definition.
-/

open RunThePaper.Vectors

namespace RunThePaper.Conform

/-- one sub-computation of a definition -/
structure MapEntry where
  /-- the number `k` of the clause `rtp:<spec>:c<k>` it realizes -/
  clause : Nat
  /-- the clauses of the earlier entries it consumes -/
  uses : List Nat
  /-- its tensor on one case at an assignment, as `Inputs.eval` computes the definition's -/
  probe : {α : Type} → [Context α] → (String → Option String) → List (String × Dense α) →
    Except String (Dense α)

/-- the sub-computations of a definition, each after the ones it consumes -/
structure ClauseMap where
  /-- the entries, in order -/
  entries : List MapEntry

/-- the clause numbers of a map, in order -/
def ClauseMap.clauses (m : ClauseMap) : List Nat := m.entries.map (·.clause)

/-- refuse a map that names a clause twice or whose entry consumes an entry not before it -/
def ClauseMap.check (m : ClauseMap) : Except String Unit :=
  m.entries.zipIdx.forM fun (e, i) => do
    let before := (m.entries.take i).map (·.clause)
    if before.contains e.clause then throw s!"clause {e.clause} is mapped twice"
    for u in e.uses do
      unless before.contains u do throw s!"clause {e.clause} consumes clause {u}, not before it"

end RunThePaper.Conform
