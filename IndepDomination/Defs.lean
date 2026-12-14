/-
Adapted from Google DeepMind formal-conjectures:
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean
(Apache-2.0 License)
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Independent Domination Definitions (`FormalConjecturesForMathlib` Compatible)

Defines `SimpleGraph.IsDominating`, `SimpleGraph.IsIndepDominating`,
`SimpleGraph.IsNIndepDominatingSet`, and `SimpleGraph.indepDominationNumber` matching
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean`.
-/

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

/-- A set `D` is an independent dominating set for `G` if it is both independent
and dominating. -/
def IsIndepDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  G.IsIndepSet D ∧ G.IsDominating D

/-- An `n`-independent dominating set is an independent dominating set of size `n`. -/
@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

/-- The independent domination number `i(G)` is the minimum cardinality of an
independent dominating set of `G`. -/
noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

end SimpleGraph
