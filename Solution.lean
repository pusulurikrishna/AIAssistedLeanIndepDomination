module

public import IndepDomination.Defs
public import IndepDomination.MainTheorem

@[expose] public section

/-!
# Palomar Comparator Solution Module

Provides unconditional Lean 4 proofs matching `Challenge.lean`, using only the
hypotheses stated in `Challenge.lean` (`hIso` and `hEven` / `hOdd`), for both
parity cases of Cho–Choi–Park Conjecture 1.6
(`FormalConjectures/Arxiv/2107.00295/IndependentDomination.lean`).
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
  have hmain := IndepDomination.indepDominationNumber_le_of_minDegree_pos G hIso
  dsimp only at hmain ⊢
  rcases hEven with ⟨k, hk⟩
  have hdiv : (k + k) ^ 2 / 4 = k ^ 2 := by
    rw [show (k + k) ^ 2 = 4 * k ^ 2 by ring, Nat.mul_div_right _ (by omega)]
  rw [hk, hdiv] at hmain
  rw [hk]
  calc (k + k + 2) ^ 2 * G.indepDominationNumber
      = 4 * ((k ^ 2 + (k + k) + 1) * G.indepDominationNumber) := by ring
    _ ≤ 4 * ((k ^ 2 + 1) * Fintype.card V) := Nat.mul_le_mul_left 4 hmain
    _ = ((k + k) ^ 2 + 4) * Fintype.card V := by ring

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
  have hmain := IndepDomination.indepDominationNumber_le_of_minDegree_pos G hIso
  dsimp only at hmain ⊢
  rcases hOdd with ⟨k, hk⟩
  have hdiv : (2 * k + 1) ^ 2 / 4 = k ^ 2 + k := by
    rw [show (2 * k + 1) ^ 2 = 1 + 4 * (k ^ 2 + k) by ring,
      Nat.add_mul_div_left _ _ (by omega)]
    norm_num
  rw [hk, hdiv] at hmain
  rw [hk]
  calc (2 * k + 1 + 1) * (2 * k + 1 + 3) * G.indepDominationNumber
      = 4 * ((k ^ 2 + k + (2 * k + 1) + 1) * G.indepDominationNumber) := by ring
    _ ≤ 4 * ((k ^ 2 + k + 1) * Fintype.card V) := Nat.mul_le_mul_left 4 hmain
    _ = ((2 * k + 1) ^ 2 + 3) * Fintype.card V := by ring

end IndepDominationChallenge
