module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Independent Domination of Graphs with Bounded Maximum Degree Benchmark

This module is the self-contained statement surface intended for Palomar Comparator
(importing only Mathlib). It inlines the `SimpleGraph` independent-domination
definitions matching `IndepDomination/Defs.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean`, together
with both Conjecture 1.6 theorems from
`FormalConjectures/Arxiv/2107.00295/IndependentDomination.lean`
(Cho–Choi–Park, `arXiv:2107.00295`; proved by Cho–Kim–Kim–Oum, `arXiv:2202.09594`,
J. Combin. Theory Ser. B 158 (2023), 341–352, Corollary 1.3).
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

namespace IndepDominationChallenge

/-- **Conjecture 1.6 (Even case).**
For a nonempty isolate-free graph `G` on `n` vertices, if `D = G.maxDegree` is even,
then `(D + 2)^2 * i(G) ≤ (D^2 + 4) * n`. -/
theorem independentDominationEven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hIso : 0 < G.minDegree) (hEven : Even G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 2) ^ 2 * i ≤ (D ^ 2 + 4) * n := by
  sorry

/-- **Conjecture 1.6 (Odd case).**
For a nonempty isolate-free graph `G` on `n` vertices, if `D = G.maxDegree` is odd,
then `(D + 1) * (D + 3) * i(G) ≤ (D^2 + 3) * n`. -/
theorem independentDominationOdd {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hIso : 0 < G.minDegree) (hOdd : Odd G.maxDegree) :
    let D := G.maxDegree
    let i := G.indepDominationNumber
    let n := Fintype.card V
    (D + 1) * (D + 3) * i ≤ (D ^ 2 + 3) * n := by
  sorry

end IndepDominationChallenge
