module

public import IndepDomination.Defs

@[expose] public section

/-!
# Independent Domination of Graphs with Bounded Maximum Degree Benchmark

This module is the small statement surface intended for Palomar Comparator.
It states both Conjecture 1.6 theorems from
`FormalConjectures/Arxiv/2107.00295/IndependentDomination.lean`
(Cho–Choi–Park, `arXiv:2107.00295`; proved by Cho–Kim–Kim–Oum, `arXiv:2202.09594`,
J. Combin. Theory Ser. B 158 (2023), 341–352, Corollary 1.3).
-/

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
