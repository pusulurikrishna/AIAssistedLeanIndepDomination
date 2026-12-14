module

/-
Copyright (c) 2026 Krishna Pusuluri and AI Assistants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import IndepDomination.Brooks
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

@[expose] public section

/-!
# Special Graphs and Extremal Equality (Cho–Kim–Kim–Oum, Section 3)

This module formalizes `InCycle`, `IsDeltaSpecial` (`Δ`-special graphs for `Δ ≥ 4`),
Proposition 3.1 (`prop:special`: `(Δ^2/4 + Δ) * i(G) = (Δ^2/4) * |V| + Δ`), and the
order lower bound `Δ^2/4 + Δ + 1 ≤ |V|` for non-trivial `Δ`-special graphs from Section 3
of Cho–Kim–Kim–Oum (`arXiv:2202.09594`).
-/

open scoped Classical
open SimpleGraph Finset

namespace IndepDomination

section CycleVertices

/-- A vertex `v` belongs to a cycle of `G` iff it has a neighbor `w` to which it remains
reachable in `G` after deleting edge `s(v, w)`. -/
def InCycle {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ w : V, G.Adj v w ∧ (G.deleteEdges ({s(v, w)} : Set (Sym2 V))).Reachable v w

/-- `InCycle` is monotone with respect to subgraph inclusion. -/
lemma inCycle_mono {V : Type*} {H G : SimpleGraph V} (hle : H ≤ G) {v : V}
    (hv : InCycle H v) : InCycle G v := by
  obtain ⟨w, hvw, p⟩ := hv
  refine ⟨w, hle hvw, ?_⟩
  obtain ⟨q⟩ := p
  exact ⟨q.map
    { toFun := id
      map_rel' := fun {a b} hab => by
        rw [SimpleGraph.deleteEdges_adj] at hab ⊢
        exact ⟨hle hab.1, hab.2⟩ }⟩

/-- If `v` has two distinct neighbors `a ≠ b` that are reachable in `G - v`, then `InCycle G v`. -/
lemma inCycle_of_two_nbrs_reachable {V : Type*} {G : SimpleGraph V} {v a b : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b)
    (hr : (G.induce ({x : V | x ≠ v} : Set V)).Reachable ⟨a, hva.ne'⟩ ⟨b, hvb.ne'⟩) :
    InCycle G v := by
  refine ⟨a, hva, ?_⟩
  obtain ⟨q⟩ := hr
  let G' := G.deleteEdges ({s(v, a)} : Set (Sym2 V))
  have hba_reach : G'.Reachable b a := by
    refine ⟨q.reverse.map
      { toFun := Subtype.val
        map_rel' := fun {x y} hxy => by
          rw [SimpleGraph.deleteEdges_adj]
          refine ⟨hxy, ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨hxv, _⟩ | ⟨_, hyv⟩)
          · exact x.2 hxv
          · exact y.2 hyv }⟩
  have hvb' : G'.Adj v b := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hvb, ?_⟩
    rw [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨-, hba⟩ | ⟨-, hbv⟩)
    · exact hab.symm hba
    · exact hvb.ne' hbv
  exact hvb'.reachable.trans hba_reach

/-- If `¬ InCycle G v`, any two distinct neighbors `a ≠ b` of `v` lie in different
components of `G - v`. -/
lemma not_reachable_avoid_of_not_inCycle {V : Type*} {G : SimpleGraph V} {v a b : V}
    (hv : ¬ InCycle G v) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) :
    ¬ (G.induce ({x : V | x ≠ v} : Set V)).Reachable ⟨a, hva.ne'⟩ ⟨b, hvb.ne'⟩ :=
  fun hr => hv (inCycle_of_two_nbrs_reachable hva hvb hab hr)

/-- If `¬ InCycle G v` and `C` is a connected subset avoiding `v`, then `v` has at most one
neighbor in `C`. -/
lemma card_nbr_inter_le_one_of_not_inCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv : ¬ InCycle G v)
    (C : Finset V) (hC_conn : (G.induce (C : Set V)).Connected) (hvC : v ∉ C) :
    (G.neighborFinset v ∩ C).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_inter, mem_nb] at ha hb
  by_contra hab
  obtain ⟨q⟩ := hC_conn.preconnected ⟨a, ha.2⟩ ⟨b, hb.2⟩
  have hr : (G.induce ({x : V | x ≠ v} : Set V)).Reachable ⟨a, ha.1.ne'⟩ ⟨b, hb.1.ne'⟩ :=
    ⟨q.map ({ toFun := fun x => ⟨x.1, fun heq => hvC (heq ▸ x.2)⟩, map_rel' := fun h => h } :
      G.induce (C : Set V) →g G.induce ({x : V | x ≠ v} : Set V))⟩
  exact hv (inCycle_of_two_nbrs_reachable ha.1 hb.1 hab hr)

/-- Any vertex `v` in a cycle has `G.degree v ≥ 2`. -/
lemma two_le_degree_of_inCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : InCycle G v) :
    2 ≤ G.degree v := by
  obtain ⟨w, hvw, ⟨q⟩⟩ := hv
  have hvw_ne : v ≠ w := hvw.ne
  cases q with
  | nil => exact (hvw_ne rfl).elim
  | @cons _ b _ hvb _ =>
    have hb_ne_w : b ≠ w := by
      intro rfl
      rw [SimpleGraph.deleteEdges_adj] at hvb
      exact hvb.2 rfl
    have hbG : G.Adj v b := by rw [SimpleGraph.deleteEdges_adj] at hvb; exact hvb.1
    have hsub : ({w, b} : Finset V) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_nb (G := G)).mpr hvw
      · exact (mem_nb (G := G)).mpr hbG
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hb_ne_w.symm, SimpleGraph.card_neighborFinset_eq_degree] at hc
    exact hc

/-- In any induced block `A` separated from its complement by a single portal vertex `v ∈ A`
with `¬ InCycle G v`, `InCycle (G.induce A)` coincides with `InCycle G`. -/
lemma inCycle_induce_of_closed {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (v : V) (hv : ¬ InCycle G v)
    (A : Set V) (hvA : v ∈ A)
    (hclosed : ∀ a ∈ A, a ≠ v → ∀ b : V, G.Adj a b → b ∈ A) :
    ∀ x : A, InCycle (G.induce A) x ↔ InCycle G x.1 := by
  intro x
  constructor
  · rintro ⟨w, hxw, ⟨q⟩⟩
    refine ⟨w.1, hxw, ⟨q.map
      { toFun := Subtype.val
        map_rel' := fun {a b} hab => by
          rw [SimpleGraph.deleteEdges_adj] at hab ⊢
          refine ⟨hab.1, ?_⟩
          intro heq
          apply hab.2
          rw [Set.mem_singleton_iff] at heq ⊢
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · rw [Subtype.ext ha, Subtype.ext hb]
          · rw [Subtype.ext ha, Subtype.ext hb, Sym2.eq_swap] }⟩⟩
  · rintro ⟨w, hxw, ⟨q⟩⟩
    have hx_ne_v : x.1 ≠ v := fun heq => hv (heq ▸ ⟨w, hxw, ⟨q⟩⟩)
    have hwA : w ∈ A := hclosed x.1 x.2 hx_ne_v w hxw
    let G' := G.deleteEdges ({s(x.1, w)} : Set (Sym2 V))
    let p : G'.Walk x.1 w := q.bypass
    have hp_nodup : p.support.Nodup := (q.bypass_isPath).support_nodup
    have hreenter : ∀ {s t : V} (r : G'.Walk s t), s ∉ A → t ∈ A → v ∈ r.support := by
      intro s t r hsA htA
      induction r with
      | nil => exact (hsA htA).elim
      | @cons a b c hab r' ihr =>
        by_cases hbA : b ∈ A
        · by_cases hbv : b = v
          · exact hbv ▸ List.mem_cons_of_mem _ (Walk.start_mem_support r')
          · have hadj : G.Adj b a := by
              rw [SimpleGraph.deleteEdges_adj] at hab; exact hab.1.symm
            exact (hsA (hclosed b hbA hbv a hadj)).elim
        · exact List.mem_cons_of_mem _ (ihr hbA htA)
    have hp_in_A : ∀ u ∈ p.support, u ∈ A := by
      suffices h : ∀ {s t : V} (r : G'.Walk s t),
          r.support.Nodup → s ∈ A → t ∈ A → ∀ u ∈ r.support, u ∈ A from
        h p hp_nodup x.2 hwA
      intro s t r hr_nodup hsA htA u hu
      induction r with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hu
        exact hu ▸ hsA
      | @cons a b c hab r' ihr =>
        simp only [Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact hsA
        · by_cases hbA : b ∈ A
          · exact ihr (List.Nodup.of_cons hr_nodup) hbA htA hu'
          · by_cases hav : a = v
            · have hv_mem : v ∈ r'.support := hreenter r' hbA htA
              have hnodup := hr_nodup
              rw [Walk.support_cons, hav, List.nodup_cons] at hnodup
              exact (hnodup.1 hv_mem).elim
            · have hadj : G.Adj a b := by
                rw [SimpleGraph.deleteEdges_adj] at hab; exact hab.1
              exact (hbA (hclosed a hsA hav b hadj)).elim
    let H' := (G.induce A).deleteEdges ({s(x, ⟨w, hwA⟩)} : Set (Sym2 A))
    have hwalkH' : ∀ {s t : V} (r : G'.Walk s t) (hs : s ∈ A) (ht : t ∈ A),
        (∀ u ∈ r.support, u ∈ A) → H'.Walk ⟨s, hs⟩ ⟨t, ht⟩ := by
      intro s t r hs ht hsupp
      induction r with
      | nil => exact .nil
      | @cons a b c hab r' ihr =>
        have hbA : b ∈ A := hsupp b (List.mem_cons_of_mem _ (Walk.start_mem_support _))
        have hstep : H'.Adj ⟨a, hs⟩ ⟨b, hbA⟩ := by
          rw [SimpleGraph.deleteEdges_adj]
          rw [SimpleGraph.deleteEdges_adj] at hab
          refine ⟨hab.1, ?_⟩
          intro heq
          apply hab.2
          rw [Set.mem_singleton_iff] at heq ⊢
          exact congrArg (Sym2.map Subtype.val) heq
        exact .cons hstep (ihr hbA ht fun u hu => hsupp u (List.mem_cons_of_mem _ hu))
    exact ⟨⟨w, hwA⟩, hxw, ⟨hwalkH' p x.2 hwA hp_in_A⟩⟩

/-- In a connected graph, if `¬ InCycle G v` and `v` has degree `≥ 2`, then `G - v` is disconnected. -/
lemma not_connected_erase_of_not_inCycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv : ¬ InCycle G v)
    (hdeg2 : 2 ≤ G.degree v) :
    ¬ (G.induce ({x : V | x ≠ v} : Set V)).Connected := by
  intro hConn
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg2
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v).card)
  rw [mem_nb] at ha hb
  exact not_reachable_avoid_of_not_inCycle hv ha hb hab
    (hConn.preconnected ⟨a, ha.ne'⟩ ⟨b, hb.ne'⟩)

end CycleVertices

section SpecialDef

/-- A finite connected graph `G` is `Δ`-special (`IsDeltaSpecial Δ G`) if:
(i) every vertex in a cycle has degree `Δ`,
(ii) every edge has at least one endpoint in a cycle, and
(iii) every connected component of `G[X]` (induced on cycle vertices `X`) is either
`K_{⌈Δ/2⌉+1}`, `K_{⌊Δ/2⌋+1}`, or (when `Δ = 4`) a `2`-regular odd cycle component. -/
def IsDeltaSpecial {V : Type*} [Fintype V] [DecidableEq V]
    (Δ : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧
  (∀ v : V, InCycle G v → G.degree v = Δ) ∧
  (∀ u v : V, G.Adj u v → InCycle G u ∨ InCycle G v) ∧
  (∀ c : (G.induce {v : V | InCycle G v}).ConnectedComponent,
    let C : Finset V := Finset.univ.filter fun v =>
      ∃ hv : InCycle G v, (G.induce {v : V | InCycle G v}).connectedComponentMk ⟨v, hv⟩ = c
    (C.card = (Δ + 1) / 2 + 1 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) ∨
    (C.card = Δ / 2 + 1 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) ∨
    (Δ = 4 ∧ Odd C.card ∧ 3 ≤ C.card ∧
      ∀ a ∈ C, ((G.neighborFinset a).filter fun b => InCycle G b).card = 2))

/-- If `G` is `Δ`-special and has no cycle vertices (`X = ∅`), then `|V| = 1` and `i(G) = 1`. -/
lemma special_of_no_cycles {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hSp : IsDeltaSpecial Δ G) (hX : ∀ v : V, ¬ InCycle G v) :
    Fintype.card V = 1 ∧ G.indepDominationNumber = 1 := by
  obtain ⟨v₀⟩ := hSp.1.nonempty
  have hnoedge : ∀ a b : V, ¬ G.Adj a b := fun a b hab =>
    (hSp.2.2.1 a b hab).elim (hX a) (hX b)
  have hall : ∀ v : V, v = v₀ := fun v => by
    obtain ⟨p⟩ := hSp.1.preconnected v v₀
    cases p with
    | nil => rfl
    | cons hadj _ => exact (hnoedge _ _ hadj).elim
  have hV1 : Fintype.card V = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨v₀, hall⟩
  have hD_pos : 1 ≤ G.indepDominationNumber := by
    obtain ⟨S, -, hDom, hcard⟩ := exists_isNIndepDominatingSet_indepDominationNumber G
    rcases hDom v₀ with hmem | ⟨w, hw, _⟩
    · rw [← hcard]; exact Finset.card_pos.mpr ⟨v₀, hmem⟩
    · rw [← hcard]; exact Finset.card_pos.mpr ⟨w, hw⟩
  have hD_le : G.indepDominationNumber ≤ 1 := by
    have hind : G.IsIndepSet (({v₀} : Finset V) : Set V) := by
      rw [G.isIndepSet_iff]
      intro a ha b hb hab
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact (hab (ha.trans hb.symm)).elim
    have hdom : G.IsDominating (({v₀} : Finset V) : Set V) := fun v => by
      left; simp [hall v]
    have hle := indepDominationNumber_le_of_isIndepDominating G hind hdom
    simpa using hle
  exact ⟨hV1, le_antisymm hD_le hD_pos⟩

end SpecialDef

section SingleComponentSpecial

/-- Bipartite degree sum equality for any two vertex subsets `A, B : Finset V`:
`∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card`. -/
lemma sum_card_nbr_inter_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hL : ∀ a, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := fun a => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext b; simp [and_comm]
  have hR : ∀ b, (G.neighborFinset b ∩ A).card = ∑ a ∈ A, if G.Adj a b then 1 else 0 := fun b => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext a; simp [and_comm, adj_comm]
  simp_rw [hL, hR]
  exact Finset.sum_comm

/-- In a connected `2`-regular graph `C` of odd order `≥ 3`, deleting any vertex `w₀` yields
a bipartite graph with an independent set `S` of size `(m - 1)/2` avoiding `w₀` that contains a
neighbor `u₁` of `w₀`. -/
lemma card_colorClass_eq_of_oddCycle_del {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj]
    (hC_conn : C.Connected) (hC_odd : Odd (Fintype.card V)) (_hC_3 : 3 ≤ Fintype.card V)
    (hC_reg : ∀ v : V, C.degree v = 2) (w₀ : V) :
    ∃ (u₁ : V) (S : Finset V), (∀ x : V, x ∉ S → ∃ y ∈ S, C.Adj x y) ∧
      C.Adj w₀ u₁ ∧ w₀ ∉ S ∧ u₁ ∈ S ∧
      C.IsIndepSet (S : Set V) ∧ 2 * S.card + 1 = Fintype.card V := by
  let S_w : Set V := {x : V | x ≠ w₀}
  let H : SimpleGraph S_w := C.induce S_w
  have hw₀_2 : (C.neighborFinset w₀).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hC_reg w₀]
  obtain ⟨u₁, hu1_mem, u₂, hu2_mem, hu12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (C.neighborFinset w₀).card)
  have hw0u1 : C.Adj w₀ u₁ := (mem_nb (G := C)).mp hu1_mem
  have hw0u2 : C.Adj w₀ u₂ := (mem_nb (G := C)).mp hu2_mem
  have hC_sub : C.neighborFinset w₀ = {u₁, u₂} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hu1_mem
      · exact hu2_mem) (by rw [Finset.card_pair hu12, hw₀_2])).symm
  have hH_deg : ∀ x : S_w, H.degree x = if x.1 = u₁ ∨ x.1 = u₂ then 1 else 2 := fun x => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : (H.neighborFinset x).image Subtype.val = (C.neighborFinset x.1).erase w₀ := by
      ext y
      rw [Finset.mem_image, Finset.mem_erase, mem_nb]
      constructor
      · rintro ⟨y', hy', rfl⟩
        exact ⟨y'.2, (mem_nb (G := H)).mp hy'⟩
      · rintro ⟨hyw, hxy⟩
        exact ⟨⟨y, hyw⟩, (mem_nb (G := H)).mpr hxy, rfl⟩
    have hc1 := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc1
    rw [hc1]
    by_cases hx : x.1 = u₁ ∨ x.1 = u₂
    · rw [if_pos hx]
      have hw_mem : w₀ ∈ C.neighborFinset x.1 := by
        rw [mem_nb]
        rcases hx with rfl | rfl
        · exact hw0u1.symm
        · exact hw0u2.symm
      rw [Finset.card_erase_of_mem hw_mem, SimpleGraph.card_neighborFinset_eq_degree, hC_reg x.1]
    · rw [if_neg hx]
      have hw_nmem : w₀ ∉ C.neighborFinset x.1 := by
        rw [mem_nb]
        intro hxw
        have hxmem := (mem_nb (G := C)).mpr hxw.symm
        rw [hC_sub, Finset.mem_insert, Finset.mem_singleton] at hxmem
        exact hx hxmem
      rw [Finset.erase_eq_of_notMem hw_nmem, SimpleGraph.card_neighborFinset_eq_degree, hC_reg x.1]
  have hH_conn : H.Connected := by
    have hreach1 : ∀ x : S_w, H.Reachable x ⟨u₁, hw0u1.ne'⟩ := by
      by_contra hbad
      push Not at hbad
      obtain ⟨x₀, hx₀⟩ := hbad
      let K : Finset S_w := Finset.univ.filter fun x => H.Reachable x₀ x
      have hK_closed : ∀ x ∈ K, ∀ y : S_w, H.Adj x y → y ∈ K := fun x hx y hxy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hxy.reachable⟩
      have hu1_nK : ⟨u₁, hw0u1.ne'⟩ ∉ K := fun hu1 =>
        hx₀ (Finset.mem_filter.mp hu1).2
      have hu2_in_K : ⟨u₂, hw0u2.ne'⟩ ∈ K := by
        by_contra hu2_nK
        obtain ⟨p⟩ := hC_conn.preconnected x₀.1 w₀
        have hrec : ∀ {a b : V} (q : C.Walk a b), (ha : a ≠ w₀) → ⟨a, ha⟩ ∈ K → b = w₀ →
            False := by
          intro a b q ha haK hb
          induction q with
          | nil => exact ha hb
          | @cons s t _ hst _ ihq =>
            by_cases htw : t = w₀
            · subst htw
              have hs_mem := (mem_nb (G := C)).mpr hst.symm
              rw [hC_sub, Finset.mem_insert, Finset.mem_singleton] at hs_mem
              rcases hs_mem with rfl | rfl
              · exact hu1_nK haK
              · exact hu2_nK haK
            · exact ihq htw (hK_closed ⟨s, ha⟩ haK ⟨t, htw⟩ hst) hb
        exact hrec p x₀.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩) rfl
      let HK := H.induce (K : Set S_w)
      have hHK_deg : ∀ x : (K : Set S_w), HK.degree x = H.degree x.1 := fun x =>
        degree_induce_of_isolated_closed H K hK_closed x
      have hsum := HK.sum_degrees_eq_twice_card_edges
      have hsum_odd : Odd (∑ x : (K : Set S_w), HK.degree x) := by
        have hu2K : (⟨⟨u₂, hw0u2.ne'⟩, hu2_in_K⟩ : (K : Set S_w)) ∈ Finset.univ := Finset.mem_univ _
        have hdeg_sum : ∑ x : (K : Set S_w), HK.degree x =
            ∑ x : (K : Set S_w), (if x.1.1 = u₂ then 1 else 2) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hHK_deg x, hH_deg x.1]
          by_cases hx2 : x.1.1 = u₂
          · rw [if_pos (Or.inr hx2), if_pos hx2]
          · have hx1 : x.1.1 ≠ u₁ := fun h => hu1_nK (by
              have hx1' : x.1 = ⟨u₁, hw0u1.ne'⟩ := Subtype.ext h
              rw [← hx1']; exact x.2)
            rw [if_neg (fun h => h.elim hx1 hx2), if_neg hx2]
        rw [hdeg_sum, ← Finset.add_sum_erase Finset.univ _ hu2K]
        have hrest : ∀ x ∈ (Finset.univ : Finset (K : Set S_w)).erase ⟨⟨u₂, hw0u2.ne'⟩, hu2_in_K⟩,
            (if x.1.1 = u₂ then 1 else 2) = 2 := fun x hx => by
          rw [if_neg fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext (Subtype.ext h))]
        rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem hu2K,
          Finset.card_univ, smul_eq_mul, if_pos rfl]
        have hposK : 1 ≤ Fintype.card (K : Set S_w) := Fintype.card_pos_iff.mpr
          ⟨⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩⟩⟩
        rw [Nat.odd_iff]; omega
      rw [hsum, two_mul] at hsum_odd
      exact (Nat.not_odd_iff_even.mpr ⟨HK.edgeFinset.card, rfl⟩) hsum_odd
    exact
      { preconnected := fun a b => (hreach1 a).trans (hreach1 b).symm
        nonempty := ⟨⟨u₁, hw0u1.ne'⟩⟩ }
  have hH_deg2 : ∀ x : S_w, H.degree x ≤ 2 := fun x => by rw [hH_deg x]; split_ifs <;> omega
  have hH_deg_lt : H.degree ⟨u₁, hw0u1.ne'⟩ < 2 := by
    rw [hH_deg ⟨u₁, hw0u1.ne'⟩, if_pos (Or.inl rfl)]
    omega
  obtain ⟨col⟩ := colorable_of_connected_deg_lt H (by omega : 0 < 2) hH_conn hH_deg2
    ⟨u₁, hw0u1.ne'⟩ hH_deg_lt
  let c₀ := col ⟨u₁, hw0u1.ne'⟩
  let c₁ : Fin 2 := if c₀ = 0 then 1 else 0
  have hc1_ne : c₁ ≠ c₀ := by
    dsimp [c₁]
    split_ifs with h
    · exact h ▸ (by decide)
    · exact Ne.symm h
  have hcol_ne : col ⟨u₂, hw0u2.ne'⟩ ≠ c₀ := by
    intro hce
    let colC : V → Fin 2 := fun v => if hv : v = w₀ then c₁ else col ⟨v, hv⟩
    have hC_2col : C.Coloring (Fin 2) := Coloring.mk colC fun {a b} hab => by
      by_cases haw : a = w₀
      · subst haw
        have hbw := hab.ne'
        simp only [colC, ↓reduceDIte, hbw]
        have hb_mem := (mem_nb (G := C)).mpr hab
        rw [hC_sub, Finset.mem_insert, Finset.mem_singleton] at hb_mem
        rcases hb_mem with rfl | rfl
        · exact hc1_ne
        · exact hce.symm ▸ hc1_ne
      · by_cases hbw : b = w₀
        · subst hbw
          simp only [colC, haw, ↓reduceDIte]
          have ha_mem := (mem_nb (G := C)).mpr hab.symm
          rw [hC_sub, Finset.mem_insert, Finset.mem_singleton] at ha_mem
          rcases ha_mem with rfl | rfl
          · exact hc1_ne.symm
          · exact (hce.symm ▸ hc1_ne).symm
        · simp only [colC, haw, hbw, ↓reduceDIte]
          exact col.valid hab
    let A₀ : Finset V := Finset.univ.filter fun v => hC_2col v = 0
    let A₁ : Finset V := Finset.univ.filter fun v => hC_2col v = 1
    have hsum_eq := sum_card_nbr_inter_eq C A₀ A₁
    have hL : ∑ a ∈ A₀, (C.neighborFinset a ∩ A₁).card = 2 * A₀.card := by
      have hi : ∀ a ∈ A₀, (C.neighborFinset a ∩ A₁).card = 2 := fun a ha => by
        have hsub : C.neighborFinset a ⊆ A₁ := fun b hb => by
          have ha0 : hC_2col a = 0 := (Finset.mem_filter.mp ha).2
          have hne := hC_2col.valid ((mem_nb (G := C)).mp hb)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
          have h2 := (hC_2col b).isLt
          have hne' : (hC_2col a).val ≠ (hC_2col b).val := fun h => hne (Fin.ext h)
          rw [ha0] at hne'
          omega
        rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree, hC_reg a]
      rw [Finset.sum_congr rfl hi, Finset.sum_const, smul_eq_mul, mul_comm]
    have hR : ∑ b ∈ A₁, (C.neighborFinset b ∩ A₀).card = 2 * A₁.card := by
      have hi : ∀ b ∈ A₁, (C.neighborFinset b ∩ A₀).card = 2 := fun b hb => by
        have hsub : C.neighborFinset b ⊆ A₀ := fun a ha => by
          have hb1 : hC_2col b = 1 := (Finset.mem_filter.mp hb).2
          have hne := hC_2col.valid ((mem_nb (G := C)).mp ha)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
          have h2 := (hC_2col a).isLt
          have hne' : (hC_2col b).val ≠ (hC_2col a).val := fun h => hne (Fin.ext h)
          rw [hb1] at hne'
          omega
        rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree, hC_reg b]
      rw [Finset.sum_congr rfl hi, Finset.sum_const, smul_eq_mul, mul_comm]
    have huniv : A₀ ∪ A₁ = Finset.univ := by
      ext v; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h2 := (hC_2col v).isLt
      by_cases h0 : (hC_2col v).val = 0
      · left; exact Fin.ext h0
      · right; exact Fin.ext (by omega)
    have hdisj : Disjoint A₀ A₁ := by
      rw [Finset.disjoint_left]; intro v hv0 hv1
      have h0 := (Finset.mem_filter.mp hv0).2
      have h1 := (Finset.mem_filter.mp hv1).2
      exact absurd (h0.symm.trans h1) (by decide)
    have hcard_sum : A₀.card + A₁.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
    rw [Nat.odd_iff] at hC_odd
    omega
  let S₀ : Finset S_w := Finset.univ.filter fun x => col x = c₀
  let S₁ : Finset S_w := Finset.univ.filter fun x => col x ≠ c₀
  have hu1_S0 : (⟨u₁, hw0u1.ne'⟩ : S_w) ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hu2_S1 : (⟨u₂, hw0u2.ne'⟩ : S_w) ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcol_ne⟩
  have hsumH := sum_card_nbr_inter_eq H S₀ S₁
  have hL : ∑ a ∈ S₀, (H.neighborFinset a ∩ S₁).card = 2 * S₀.card - 1 := by
    have heq : ∑ a ∈ S₀, (H.neighborFinset a ∩ S₁).card = ∑ a ∈ S₀, H.degree a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have hsub : H.neighborFinset a ⊆ S₁ := fun b hb =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbc =>
          col.valid ((mem_nb (G := H)).mp hb) ((Finset.mem_filter.mp ha).2.trans hbc.symm)⟩
      rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree]
    rw [heq, ← Finset.add_sum_erase S₀ _ hu1_S0, hH_deg ⟨u₁, hw0u1.ne'⟩, if_pos (Or.inl rfl)]
    have hrest : ∀ a ∈ S₀.erase ⟨u₁, hw0u1.ne'⟩, H.degree a = 2 := fun a ha => by
      have haS0 := Finset.erase_subset _ _ ha
      have ha_ne1 : a.1 ≠ u₁ := fun h => (Finset.mem_erase.mp ha).1 (Subtype.ext h)
      have ha_ne2 : a.1 ≠ u₂ := fun h =>
        hcol_ne ((congrArg col (Subtype.ext h)).symm.trans (Finset.mem_filter.mp haS0).2)
      rw [hH_deg a, if_neg (fun h => h.elim ha_ne1 ha_ne2)]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hu1_S0]
    have hpos0 : 1 ≤ S₀.card := Finset.card_pos.mpr ⟨_, hu1_S0⟩
    omega
  have hR : ∑ b ∈ S₁, (H.neighborFinset b ∩ S₀).card = 2 * S₁.card - 1 := by
    have heq : ∑ b ∈ S₁, (H.neighborFinset b ∩ S₀).card = ∑ b ∈ S₁, H.degree b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hsub : H.neighborFinset b ⊆ S₀ := fun a ha => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
        have hbne : (col b).val ≠ c₀.val := fun h =>
          (Finset.mem_filter.mp hb).2 (Fin.ext h)
        have hva : (col a).val ≠ (col b).val := fun h =>
          col.valid ((mem_nb (G := H)).mp ha).symm (Fin.ext h)
        have h2a := (col a).isLt
        have h2b := (col b).isLt
        have h2c := c₀.isLt
        omega
      rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree]
    rw [heq, ← Finset.add_sum_erase S₁ _ hu2_S1, hH_deg ⟨u₂, hw0u2.ne'⟩, if_pos (Or.inr rfl)]
    have hrest : ∀ b ∈ S₁.erase ⟨u₂, hw0u2.ne'⟩, H.degree b = 2 := fun b hb => by
      have hbS1 := Finset.erase_subset _ _ hb
      have hb_ne2 : b.1 ≠ u₂ := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
      have hb_ne1 : b.1 ≠ u₁ := fun h =>
        (Finset.mem_filter.mp hbS1).2 (congrArg col (Subtype.ext h))
      rw [hH_deg b, if_neg (fun h => h.elim hb_ne1 hb_ne2)]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const, smul_eq_mul,
      Finset.card_erase_of_mem hu2_S1]
    have hpos1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨_, hu2_S1⟩
    omega
  have hcard_S01 : S₀.card = S₁.card := by
    have hpos0 : 1 ≤ S₀.card := Finset.card_pos.mpr ⟨_, hu1_S0⟩
    have hpos1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨_, hu2_S1⟩
    omega
  have hS01_sum : S₀.card + S₁.card = Fintype.card S_w := by
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]; intro x hx0 hx1
      exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx0).2
    have huniv : S₀ ∪ S₁ = Finset.univ := by
      ext x; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (eq_or_ne _ _)
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hSw_card : Fintype.card S_w + 1 = Fintype.card V := by
    let Fs : Finset V := Finset.univ.erase w₀
    have hFs_card : Fs.card + 1 = Fintype.card V := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w₀), Finset.card_univ]
      have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w₀⟩
      omega
    let e : S_w ≃ Fs :=
      { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe Fs]
    exact hFs_card
  let S : Finset V := S₀.image Subtype.val
  have hdom_all : ∀ x : V, x ∉ S → ∃ y ∈ S, C.Adj x y := fun x hx => by
    by_cases hxw : x = w₀
    · subst hxw
      exact ⟨u₁, Finset.mem_image.mpr ⟨⟨u₁, hw0u1.ne'⟩, hu1_S0, rfl⟩, hw0u1⟩
    · have hxH_deg : 0 < H.degree ⟨x, hxw⟩ := by rw [hH_deg ⟨x, hxw⟩]; split_ifs <;> omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hxH_deg
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hxH_deg
      have hxyH := (mem_nb (G := H)).mp hy
      have hx_ne : col ⟨x, hxw⟩ ≠ c₀ := fun hc =>
        hx (Finset.mem_image.mpr ⟨⟨x, hxw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩)
      have hy_eq : col y = c₀ := by
        apply Fin.ext
        have hne := col.valid hxyH
        have h2x := (col ⟨x, hxw⟩).isLt
        have h2y := (col y).isLt
        have h2c := c₀.isLt
        have h1 : (col ⟨x, hxw⟩).val ≠ c₀.val := fun h => hx_ne (Fin.ext h)
        have h2 : (col ⟨x, hxw⟩).val ≠ (col y).val := fun h => hne (Fin.ext h)
        omega
      exact ⟨y.1, Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_eq⟩, rfl⟩, hxyH⟩
  refine ⟨u₁, S, hdom_all, hw0u1, ?_, ?_, ?_, ?_⟩
  · simp only [S, Finset.mem_image, not_exists, not_and]
    intro x _ hxw; exact x.2 hxw
  · exact Finset.mem_image.mpr ⟨⟨u₁, hw0u1.ne'⟩, hu1_S0, rfl⟩
  · rw [C.isIndepSet_iff]
    intro a ha b hb _ hab
    simp only [S, Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact col.valid hab ((Finset.mem_filter.mp ha').2.trans (Finset.mem_filter.mp hb').2.symm)
  · have hScard : S.card = S₀.card := Finset.card_image_of_injective _ Subtype.val_injective
    omega

/-- Common structure of a single-component non-empty `Δ`-special graph `G`:
every non-cycle vertex has degree `1` and a unique cycle-vertex neighbor. -/
private lemma single_component_leaf_structure {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (_hΔ : 4 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hSp : IsDeltaSpecial Δ G)
    (hX_ne : (Finset.univ.filter (InCycle G)).Nonempty)
    (hX_conn : (G.induce ({v : V | InCycle G v} : Set V)).Connected) :
    let X : Finset V := Finset.univ.filter (InCycle G)
    ∃ r : ℕ,
      (r = (Δ + 1) / 2 ∨ r = Δ / 2 ∨ (Δ = 4 ∧ r = 2)) ∧
      r < Δ ∧
      (∀ x ∈ X, ((G.neighborFinset x).filter (InCycle G)).card = r) ∧
      (∀ x ∈ X, ((G.neighborFinset x).filter (fun y => ¬ InCycle G y)).card = Δ - r) ∧
      (∀ y : V, ¬ InCycle G y → ∃! x ∈ X, G.Adj y x) ∧
      (∀ y : V, ¬ InCycle G y → G.degree y = 1) ∧
      Fintype.card V = X.card * (Δ - r + 1) ∧
      (((∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj a b) ∧ X.card = r + 1) ∨
        (Δ = 4 ∧ r = 2 ∧ Odd X.card ∧ 3 ≤ X.card ∧
          ∀ x : (X : Set V), (G.induce (X : Set V)).degree x = 2)) := by
  let X : Finset V := Finset.univ.filter (InCycle G)
  obtain ⟨x₀, hx₀⟩ := hX_ne
  let c₀ : (G.induce {v : V | InCycle G v}).ConnectedComponent :=
    (G.induce {v : V | InCycle G v}).connectedComponentMk ⟨x₀, (Finset.mem_filter.mp hx₀).2⟩
  have hcomp_eq_X : Finset.univ.filter (fun v =>
      ∃ hv : InCycle G v, (G.induce {v : V | InCycle G v}).connectedComponentMk ⟨v, hv⟩ = c₀) = X := by
    ext v
    simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv, _⟩; exact hv
    · intro hv
      refine ⟨hv, ConnectedComponent.eq.mpr (hX_conn.preconnected ⟨v, hv⟩
        ⟨x₀, (Finset.mem_filter.mp hx₀).2⟩)⟩
  have hcomp := hSp.2.2.2 c₀
  rw [hcomp_eq_X] at hcomp
  have hleaf_uniq : ∀ y : V, ¬ InCycle G y → ∃! x ∈ X, G.Adj y x := by
    intro y hy
    have hEx : ∃ x ∈ X, G.Adj y x := by
      have hX_not_univ : y ∉ X := fun h => hy (Finset.mem_filter.mp h).2
      obtain ⟨p⟩ := hSp.1.preconnected y x₀
      have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∉ X → b ∈ X → ∃ x ∈ X, G.Adj a x := by
        intro a b q ha hb
        induction q with
        | nil => exact (ha hb).elim
        | @cons s t _ hst _ ihq =>
          by_cases htX : t ∈ X
          · exact ⟨t, htX, hst⟩
          · obtain ⟨_, _, htx⟩ := ihq htX hb
            exact ((hSp.2.2.1 s t hst).elim (fun hs => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩))
              (fun ht => htX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))).elim
      exact hwalk p hX_not_univ hx₀
    obtain ⟨x, hxX, hyx⟩ := hEx
    refine ⟨x, ⟨hxX, hyx⟩, ?_⟩
    rintro x' ⟨hx'X, hyx'⟩
    have hX_set_conn : (G.induce (X : Set V)).Connected := by
      have hreach : ∀ a b : (X : Set V), (G.induce (X : Set V)).Reachable a b := by
        intro a b
        have hr := hX_conn.preconnected ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
          ⟨b.1, (Finset.mem_filter.mp b.2).2⟩
        obtain ⟨q⟩ := hr
        exact ⟨q.map ({ toFun := fun z => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩, map_rel' := fun h => h } :
          G.induce ({v : V | InCycle G v} : Set V) →g G.induce (X : Set V))⟩
      exact { preconnected := hreach, nonempty := ⟨⟨x₀, hx₀⟩⟩ }
    have hyX : y ∉ X := fun h => hy (Finset.mem_filter.mp h).2
    have hcard_le1 := card_nbr_inter_le_one_of_not_inCycle G y hy X hX_set_conn hyX
    rw [Finset.card_le_one] at hcard_le1
    exact (hcard_le1 _ (Finset.mem_inter.mpr ⟨(mem_nb (G := G)).mpr hyx', hx'X⟩)
      _ (Finset.mem_inter.mpr ⟨(mem_nb (G := G)).mpr hyx, hxX⟩))
  have hleaf_deg : ∀ y : V, ¬ InCycle G y → G.degree y = 1 := by
    intro y hy
    obtain ⟨x, ⟨_, hyx⟩, hx_uniq⟩ := hleaf_uniq y hy
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset y = {x} := by
      ext z
      rw [mem_nb, Finset.mem_singleton]
      constructor
      · intro hyz
        rcases hSp.2.2.1 y z hyz with hyc | hzc
        · exact (hy hyc).elim
        · exact hx_uniq z ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc⟩, hyz⟩
      · intro rfl; exact hyx
    rw [hsub, Finset.card_singleton]
  have hcard_V_of : ∀ r : ℕ, (∀ x ∈ X, ((G.neighborFinset x).filter (InCycle G)).card = r) →
      (∀ x ∈ X, ((G.neighborFinset x).filter (fun y => ¬ InCycle G y)).card = Δ - r) →
      Fintype.card V = X.card * (Δ - r + 1) := by
    intro r _ hr_out
    let Y : Finset V := Finset.univ.filter fun y => ¬ InCycle G y
    have hdisj : Disjoint X Y := by
      rw [Finset.disjoint_left]; intro v hvX hvY
      exact (Finset.mem_filter.mp hvY).2 (Finset.mem_filter.mp hvX).2
    have huniv : X ∪ Y = Finset.univ := by
      ext v; simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    have hV_sum : Fintype.card V = X.card + Y.card := by
      rw [← Finset.card_univ, ← huniv, Finset.card_union_of_disjoint hdisj]
    have hY_part : Y = X.biUnion (fun x => (G.neighborFinset x).filter fun y => ¬ InCycle G y) := by
      ext y
      simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, mem_nb]
      constructor
      · intro hy
        obtain ⟨x, ⟨hxX, hyx⟩, _⟩ := hleaf_uniq y hy
        exact ⟨x, hxX, hyx.symm, hy⟩
      · rintro ⟨x, _, _, hy⟩; exact hy
    have hY_disj : Set.PairwiseDisjoint (X : Set V)
        (fun x => (G.neighborFinset x).filter fun y => ¬ InCycle G y) := by
      intro x1 hx1 x2 hx2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_filter, mem_nb] at hy1 hy2
      obtain ⟨_, _, hx_uniq⟩ := hleaf_uniq y hy1.2
      exact hne ((hx_uniq x1 ⟨hx1, hy1.1.symm⟩).trans (hx_uniq x2 ⟨hx2, hy2.1.symm⟩).symm)
    have hY_card : Y.card = X.card * (Δ - r) := by
      rw [hY_part, Finset.card_biUnion hY_disj,
        Finset.sum_congr rfl fun x hx => hr_out x hx, Finset.sum_const, smul_eq_mul]
    rw [hV_sum, hY_card]
    ring
  have hsplit_deg : ∀ (r : ℕ),
      (∀ x ∈ X, ((G.neighborFinset x).filter (InCycle G)).card = r) →
      ∀ x ∈ X, ((G.neighborFinset x).filter (fun y => ¬ InCycle G y)).card = Δ - r := by
    intro r hr_in x hx
    have hdisj : Disjoint ((G.neighborFinset x).filter (InCycle G))
        ((G.neighborFinset x).filter fun y => ¬ InCycle G y) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      exact (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy1).2
    have huniv : (G.neighborFinset x).filter (InCycle G) ∪
        (G.neighborFinset x).filter (fun y => ¬ InCycle G y) = G.neighborFinset x := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hc := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
      hSp.2.1 x (Finset.mem_filter.mp hx).2, hr_in x hx] at hc
    omega
  rcases hcomp with ⟨hcard, hcliq⟩ | ⟨hcard, hcliq⟩ | ⟨rfl, hodd, h3, hreg⟩
  · let r := (Δ + 1) / 2
    have hr_in : ∀ x ∈ X, ((G.neighborFinset x).filter (InCycle G)).card = r := fun x hx => by
      have heq : (G.neighborFinset x).filter (InCycle G) = X.erase x := by
        ext y
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mem_nb]
        constructor
        · rintro ⟨hxy, hy⟩; exact ⟨hxy.ne', hy⟩
        · rintro ⟨hyx, hy⟩; exact ⟨hcliq x hx y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) hyx.symm, hy⟩
      rw [heq, Finset.card_erase_of_mem hx, hcard]
      omega
    have hr_out := hsplit_deg r hr_in
    refine ⟨r, Or.inl rfl, by omega, hr_in, hr_out, hleaf_uniq, hleaf_deg, hcard_V_of r hr_in hr_out,
      Or.inl ⟨hcliq, hcard⟩⟩
  · let r := Δ / 2
    have hr_in : ∀ x ∈ X, ((G.neighborFinset x).filter (InCycle G)).card = r := fun x hx => by
      have heq : (G.neighborFinset x).filter (InCycle G) = X.erase x := by
        ext y
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mem_nb]
        constructor
        · rintro ⟨hxy, hy⟩; exact ⟨hxy.ne', hy⟩
        · rintro ⟨hyx, hy⟩; exact ⟨hcliq x hx y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) hyx.symm, hy⟩
      rw [heq, Finset.card_erase_of_mem hx, hcard]
      omega
    have hr_out := hsplit_deg r hr_in
    refine ⟨r, Or.inr (Or.inl rfl), by omega, hr_in, hr_out, hleaf_uniq, hleaf_deg, hcard_V_of r hr_in hr_out,
      Or.inl ⟨hcliq, hcard⟩⟩
  · have hr_in : ∀ x ∈ X, ((G.neighborFinset x).filter (InCycle G)).card = 2 := hreg
    have hr_out := hsplit_deg 2 hr_in
    refine ⟨2, Or.inr (Or.inr ⟨rfl, rfl⟩), by omega, hr_in, hr_out, hleaf_uniq, hleaf_deg,
      hcard_V_of 2 hr_in hr_out, Or.inr ⟨rfl, rfl, hodd, h3, fun x => ?_⟩⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have himg : ((G.induce (X : Set V)).neighborFinset x).image Subtype.val =
        (G.neighborFinset x.1).filter (InCycle G) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
        X, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y', hy', rfl⟩
        exact ⟨hy', (Finset.mem_filter.mp y'.2).2⟩
      · rintro ⟨hxy, hyc⟩
        exact ⟨⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc⟩⟩, hxy, rfl⟩
    have hc := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
    rw [hc, hr_in x.1 x.2]

/-- **Proposition 3.1 (Single-Component Case + Leaf Witness)** (`arXiv:2202.09594`):
When `G` is `Δ`-special (`4 ≤ Δ`) and `G[X]` is nonempty and connected,
`(Δ^2/4 + Δ) * i(G) = (Δ^2/4) * |V| + Δ`, and every degree-`1` vertex `v` belongs to some
minimum independent dominating set `S` whose remaining vertices `S \ {v}` dominate `G - v`. -/
private theorem special_single_component_prop {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (hΔ : 4 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hSp : IsDeltaSpecial Δ G)
    (hX_ne : (Finset.univ.filter (InCycle G)).Nonempty)
    (hX_conn : (G.induce ({v : V | InCycle G v} : Set V)).Connected) :
    (Δ ^ 2 / 4 + Δ) * G.indepDominationNumber = (Δ ^ 2 / 4) * Fintype.card V + Δ ∧
    ∀ v : V, G.degree v = 1 →
      ∃ S : Finset V, G.IsNIndepDominatingSet G.indepDominationNumber S ∧ v ∈ S ∧
        ∀ x : V, x ≠ v → x ∈ S ∨ ∃ y ∈ S, y ≠ v ∧ G.Adj x y := by
  let X : Finset V := Finset.univ.filter (InCycle G)
  have hx_non := hX_ne
  obtain ⟨x₀, hx₀⟩ := hx_non
  obtain ⟨r, hr_cases, hr_lt, hr_in, hr_out, hleaf_uniq, hleaf_deg, hcardV, hC_cases⟩ :=
    single_component_leaf_structure hΔ G hSp hX_ne hX_conn
  let C_spec : SimpleGraph (X : Set V) := G.induce (X : Set V)
  have hC_conn : C_spec.Connected := by
    have hreach : ∀ a b : (X : Set V), C_spec.Reachable a b := fun a b => by
      obtain ⟨q⟩ := hX_conn.preconnected ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
        ⟨b.1, (Finset.mem_filter.mp b.2).2⟩
      exact ⟨q.map ({ toFun := fun z => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩, map_rel' := fun h => h } :
        G.induce ({v : V | InCycle G v} : Set V) →g C_spec)⟩
    exact { preconnected := hreach, nonempty := ⟨⟨x₀, hx₀⟩⟩ }
  have hIDS_formula : ∀ S : Finset V, G.IsIndepDominating (S : Set V) →
      (S ∩ X).card + (X \ S).card * (Δ - r) ≤ S.card := fun S ⟨_, hDom⟩ => by
    let Y_S : Finset V := (X \ S).biUnion fun x => (G.neighborFinset x).filter fun y => ¬ InCycle G y
    have hYS_sub_S : Y_S ⊆ S := by
      intro y hy
      rw [Finset.mem_biUnion] at hy
      obtain ⟨x, hx, hy_mem⟩ := hy
      rw [Finset.mem_sdiff] at hx
      rw [Finset.mem_filter, mem_nb] at hy_mem
      rcases hDom y with hmem | ⟨w, hw, hyw⟩
      · exact hmem
      · obtain ⟨_, _, hx'_uniq⟩ := hleaf_uniq y hy_mem.2
        rcases hSp.2.2.1 y w hyw with hyc | hwc
        · exact (hy_mem.2 hyc).elim
        · have hwx : w = x :=
            (hx'_uniq w ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwc⟩, hyw⟩).trans
              (hx'_uniq x ⟨hx.1, hy_mem.1.symm⟩).symm
          exact (hx.2 (hwx ▸ hw)).elim
    have hYS_disj_SX : Disjoint Y_S (S ∩ X) := by
      rw [Finset.disjoint_left]; intro y hyY hySX
      rw [Finset.mem_biUnion] at hyY
      obtain ⟨x, _, hy_mem⟩ := hyY
      exact (Finset.mem_filter.mp hy_mem).2 (Finset.mem_filter.mp (Finset.mem_inter.mp hySX).2).2
    have hYS_disj_fibers : Set.PairwiseDisjoint ((X \ S : Finset V) : Set V)
        (fun x => (G.neighborFinset x).filter fun y => ¬ InCycle G y) := by
      intro x1 hx1 x2 hx2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro y hy1 hy2
      rw [Finset.mem_filter, mem_nb] at hy1 hy2
      obtain ⟨_, _, hx_uniq⟩ := hleaf_uniq y hy1.2
      exact hne ((hx_uniq x1 ⟨(Finset.mem_sdiff.mp hx1).1, hy1.1.symm⟩).trans
        (hx_uniq x2 ⟨(Finset.mem_sdiff.mp hx2).1, hy2.1.symm⟩).symm)
    have hYS_card : Y_S.card = (X \ S).card * (Δ - r) := by
      rw [Finset.card_biUnion hYS_disj_fibers,
        Finset.sum_congr rfl fun x hx => hr_out x (Finset.mem_sdiff.mp hx).1,
        Finset.sum_const, smul_eq_mul]
    have hsub : (S ∩ X) ∪ Y_S ⊆ S := Finset.union_subset Finset.inter_subset_left hYS_sub_S
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hYS_disj_SX.symm, hYS_card] at hc
    exact hc
  have hbuild_IDS : ∀ (SX : Finset V), SX ⊆ X → G.IsIndepSet (SX : Set V) →
      (∀ x ∈ X \ SX, ∃ u ∈ SX, G.Adj x u) →
      ∀ (v : V) (_hv_leaf : G.degree v = 1),
      (∀ x ∈ X, G.Adj v x → x ∉ SX) →
      let S := SX ∪ (X \ SX).biUnion fun x => (G.neighborFinset x).filter fun y => ¬ InCycle G y
      G.IsIndepDominating (S : Set V) ∧ S.card = SX.card + (X \ SX).card * (Δ - r) ∧
        v ∈ S ∧ ∀ z : V, z ≠ v → z ∈ S ∨ ∃ y ∈ S, y ≠ v ∧ G.Adj z y := by
    intro SX hSX_sub hSX_ind hSX_dom v hv_deg hv_nSX
    let Y_S := (X \ SX).biUnion fun x => (G.neighborFinset x).filter fun y => ¬ InCycle G y
    let S := SX ∪ Y_S
    have hY_disj_SX : Disjoint SX Y_S := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      rw [Finset.mem_biUnion] at hy2
      obtain ⟨x, _, hy_mem⟩ := hy2
      exact (Finset.mem_filter.mp hy_mem).2 (Finset.mem_filter.mp (hSX_sub hy1)).2
    have hY_disj_fibers : Set.PairwiseDisjoint ((X \ SX : Finset V) : Set V)
        (fun x => (G.neighborFinset x).filter fun y => ¬ InCycle G y) := by
      intro x1 hx1 x2 hx2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro y hy1 hy2
      rw [Finset.mem_filter, mem_nb] at hy1 hy2
      obtain ⟨_, _, hx_uniq⟩ := hleaf_uniq y hy1.2
      exact hne ((hx_uniq x1 ⟨(Finset.mem_sdiff.mp hx1).1, hy1.1.symm⟩).trans
        (hx_uniq x2 ⟨(Finset.mem_sdiff.mp hx2).1, hy2.1.symm⟩).symm)
    have hS_ind : G.IsIndepSet (S : Set V) := by
      rw [G.isIndepSet_iff]
      intro a ha b hb hab hadj
      simp only [S, Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
      rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
      · exact (G.isIndepSet_iff.mp hSX_ind) ha1 hb1 hab hadj
      · rw [Finset.mem_biUnion] at hb2
        obtain ⟨x, hx, hb_mem⟩ := hb2
        rw [Finset.mem_filter, mem_nb] at hb_mem
        obtain ⟨_, _, hx'_uniq⟩ := hleaf_uniq b hb_mem.2
        have hxa : x = a :=
          (hx'_uniq x ⟨(Finset.mem_sdiff.mp hx).1, hb_mem.1.symm⟩).trans
            (hx'_uniq a ⟨hSX_sub ha1, hadj.symm⟩).symm
        exact (Finset.mem_sdiff.mp hx).2 (hxa ▸ ha1)
      · rw [Finset.mem_biUnion] at ha2
        obtain ⟨x, hx, ha_mem⟩ := ha2
        rw [Finset.mem_filter, mem_nb] at ha_mem
        obtain ⟨_, _, hx'_uniq⟩ := hleaf_uniq a ha_mem.2
        have hxb : x = b :=
          (hx'_uniq x ⟨(Finset.mem_sdiff.mp hx).1, ha_mem.1.symm⟩).trans
            (hx'_uniq b ⟨hSX_sub hb1, hadj⟩).symm
        exact (Finset.mem_sdiff.mp hx).2 (hxb ▸ hb1)
      · rw [Finset.mem_biUnion] at ha2 hb2
        obtain ⟨_, _, ha_mem⟩ := ha2
        obtain ⟨_, _, hb_mem⟩ := hb2
        exact (hSp.2.2.1 a b hadj).elim (Finset.mem_filter.mp ha_mem).2 (Finset.mem_filter.mp hb_mem).2
    have hv_nX : v ∉ X := fun hvX => by
      have h2 := hSp.2.1 v (Finset.mem_filter.mp hvX).2
      omega
    have hv_nC : ¬ InCycle G v := fun hvc => hv_nX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩)
    have hv_in_Y : v ∈ Y_S := by
      obtain ⟨w₀, ⟨hw0X, hvw0⟩, _⟩ := hleaf_uniq v hv_nC
      rw [Finset.mem_biUnion]
      exact ⟨w₀, Finset.mem_sdiff.mpr ⟨hw0X, hv_nSX w₀ hw0X hvw0⟩,
        Finset.mem_filter.mpr ⟨(mem_nb (G := G)).mpr hvw0.symm, hv_nC⟩⟩
    have hS_dom_rest : ∀ z : V, z ≠ v → z ∈ S ∨ ∃ y ∈ S, y ≠ v ∧ G.Adj z y := fun z hzv => by
      by_cases hzX : z ∈ X
      · by_cases hzS : z ∈ SX
        · left; exact Finset.mem_union_left _ hzS
        · obtain ⟨u, huS, hzu⟩ := hSX_dom z (Finset.mem_sdiff.mpr ⟨hzX, hzS⟩)
          have huv : u ≠ v := fun heq => hv_nX (heq ▸ hSX_sub huS)
          right; exact ⟨u, Finset.mem_union_left _ huS, huv, hzu⟩
      · have hz_nC : ¬ InCycle G z := fun hzc => hzX (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc⟩)
        obtain ⟨x, ⟨hxX, hzx⟩, _⟩ := hleaf_uniq z hz_nC
        by_cases hxS : x ∈ SX
        · have hxv : x ≠ v := fun heq => hv_nX (heq ▸ hxX)
          right; exact ⟨x, Finset.mem_union_left _ hxS, hxv, hzx⟩
        · left
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨x, Finset.mem_sdiff.mpr ⟨hxX, hxS⟩,
             Finset.mem_filter.mpr ⟨(mem_nb (G := G)).mpr hzx.symm, hz_nC⟩⟩)
    have hS_dom : G.IsDominating (S : Set V) := fun z => by
      by_cases hzv : z = v
      · left; exact hzv ▸ Finset.mem_union_right _ hv_in_Y
      · rcases hS_dom_rest z hzv with h | ⟨y, hy, _, hadj⟩
        · left; exact h
        · right; exact ⟨y, hy, hadj⟩
    have hScard : S.card = SX.card + (X \ SX).card * (Δ - r) := by
      rw [Finset.card_union_of_disjoint hY_disj_SX, Finset.card_biUnion hY_disj_fibers,
        Finset.sum_congr rfl fun x hx => hr_out x (Finset.mem_sdiff.mp hx).1,
        Finset.sum_const, smul_eq_mul]
    exact ⟨⟨hS_ind, hS_dom⟩, hScard, Finset.mem_union_right _ hv_in_Y, hS_dom_rest⟩
  rcases hC_cases with ⟨hcliq, hXcard⟩ | ⟨rfl, rfl, hodd, h3, hreg⟩
  · have hqr : r * (Δ - r) = Δ ^ 2 / 4 := by
      rcases hr_cases with rfl | rfl | ⟨rfl, rfl⟩
      · rcases Nat.even_or_odd Δ with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h1 : (k + k + 1) / 2 = k := by omega
          have h2 : (k + k) ^ 2 / 4 = k * k := by
            rw [show (k + k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_right _ (by omega)]
          have h3 : k + k - k = k := by omega
          rw [h1, h2, h3]
        · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          have h2 : (2 * k + 1) ^ 2 / 4 = k * k + k := by
            rw [show (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 by ring]
            omega
          rw [h1, h2]
          have hsub : 2 * k + 1 - (k + 1) = k := by omega
          rw [hsub]; ring
      · rcases Nat.even_or_odd Δ with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h1 : (k + k) / 2 = k := by omega
          have h2 : (k + k) ^ 2 / 4 = k * k := by
            rw [show (k + k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_right _ (by omega)]
          have h3 : k + k - k = k := by omega
          rw [h1, h2, h3]
        · have h1 : (2 * k + 1) / 2 = k := by omega
          have h2 : (2 * k + 1) ^ 2 / 4 = k * k + k := by
            rw [show (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 by ring]
            omega
          rw [h1, h2]
          have hsub : 2 * k + 1 - k = k + 1 := by omega
          rw [hsub]; ring
      · decide
    have hlow : Δ ^ 2 / 4 + 1 ≤ G.indepDominationNumber := by
      obtain ⟨S, hInd, hDom, hcard⟩ := exists_isNIndepDominatingSet_indepDominationNumber G
      rw [← hcard]
      have hf := hIDS_formula S ⟨hInd, hDom⟩
      have hSX_le1 : (S ∩ X).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        by_contra hab
        exact (G.isIndepSet_iff.mp hInd) (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
          hab (hcliq a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab)
      have hXS_eq : (X \ S).card = X.card - (S ∩ X).card := by
        have := Finset.card_sdiff_add_card_inter X S
        rw [Finset.inter_comm] at this
        omega
      rw [hXS_eq, hXcard] at hf
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hSX_le1 with h0 | h1
      · rw [h0, zero_add, Nat.sub_zero] at hf
        have hpos1 : (r + 1) * (Δ - r) ≥ r * (Δ - r) + 1 := by
          have := Nat.sub_pos_of_lt hr_lt
          nlinarith
        rw [hqr] at hpos1
        omega
      · rw [h1, show r + 1 - 1 = r by omega, hqr] at hf
        omega
    have hwitness : ∀ v : V, G.degree v = 1 →
        ∃ S : Finset V, G.IsIndepDominating (S : Set V) ∧ S.card = Δ ^ 2 / 4 + 1 ∧
          v ∈ S ∧ ∀ z : V, z ≠ v → z ∈ S ∨ ∃ y ∈ S, y ≠ v ∧ G.Adj z y := by
      intro v hv_deg
      have hv_nC : ¬ InCycle G v := fun hvc => by
        have := hSp.2.1 v hvc; omega
      obtain ⟨w₀, ⟨hw0X, hvw0⟩, _⟩ := hleaf_uniq v hv_nC
      have hr_ge2 : 2 ≤ r := by rcases hr_cases with rfl | rfl | ⟨rfl, rfl⟩ <;> omega
      obtain ⟨u₁, hu1X, hu1_ne⟩ : ∃ u₁ ∈ X, u₁ ≠ w₀ := by
        have hpos : 0 < (X.erase w₀).card := by rw [Finset.card_erase_of_mem hw0X, hXcard]; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        exact ⟨u, Finset.erase_subset _ _ hu, (Finset.mem_erase.mp hu).1⟩
      have hbuild := hbuild_IDS {u₁} (Finset.singleton_subset_iff.mpr hu1X)
        (by
          rw [G.isIndepSet_iff]; intro a ha b hb hab
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
          exact (hab (ha.trans hb.symm)).elim)
        (fun x hx => ⟨u₁, Finset.mem_singleton_self _,
          hcliq x (Finset.mem_sdiff.mp hx).1 u₁ hu1X fun heq =>
            (Finset.mem_sdiff.mp hx).2 (heq ▸ Finset.mem_singleton_self _)⟩)
        v hv_deg (fun x hx hvx => by
          obtain ⟨w, ⟨_, _⟩, huniq⟩ := hleaf_uniq v hv_nC
          have hxw0 : x = w₀ := (huniq x ⟨hx, hvx⟩).trans (huniq w₀ ⟨hw0X, hvw0⟩).symm
          rw [Finset.mem_singleton]; exact hxw0 ▸ hu1_ne.symm)
      refine ⟨_, hbuild.1, ?_, hbuild.2.2.1, hbuild.2.2.2⟩
      rw [hbuild.2.1, Finset.card_singleton, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu1X),
        Finset.card_singleton, hXcard, Nat.add_sub_cancel, hqr, add_comm]
    have hex_leaf : ∃ v : V, G.degree v = 1 := by
      have hpos_out : 0 < ((G.neighborFinset x₀).filter fun y => ¬ InCycle G y).card := by
        rw [hr_out x₀ hx₀]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_out
      exact ⟨v, hleaf_deg v (Finset.mem_filter.mp hv).2⟩
    obtain ⟨v₀, hv0⟩ := hex_leaf
    obtain ⟨S₀, hS0_id, hS0_card, _, _⟩ := hwitness v₀ hv0
    have hup := indepDominationNumber_le_of_isIndepDominating G hS0_id.1 hS0_id.2
    have hD_eq : G.indepDominationNumber = Δ ^ 2 / 4 + 1 := le_antisymm (hS0_card ▸ hup) hlow
    have hcard_eq : Fintype.card V = Δ ^ 2 / 4 + Δ + 1 := by
      rw [hcardV, hXcard, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, hqr]
      omega
    refine ⟨?_, ?_⟩
    · rw [hD_eq, hcard_eq]; ring
    · intro v hv_deg
      obtain ⟨S, hS_id, hS_card, hvS, hdom⟩ := hwitness v hv_deg
      exact ⟨S, ⟨hS_id.1, hS_id.2, hS_card.trans hD_eq.symm⟩, hvS, hdom⟩
  · have hlow : (3 * X.card + 1) / 2 ≤ G.indepDominationNumber := by
      obtain ⟨S, hInd, hDom, hcard⟩ := exists_isNIndepDominatingSet_indepDominationNumber G
      rw [← hcard]
      have hf := hIDS_formula S ⟨hInd, hDom⟩
      let A : Finset (X : Set V) := Finset.univ.filter fun x => x.1 ∈ S
      let B : Finset (X : Set V) := Finset.univ.filter fun x => x.1 ∉ S
      have hsumC := sum_card_nbr_inter_eq C_spec A B
      have hLA : ∑ a ∈ A, (C_spec.neighborFinset a ∩ B).card = 2 * A.card := by
        have hi : ∀ a ∈ A, (C_spec.neighborFinset a ∩ B).card = 2 := fun a ha => by
          have hsub : C_spec.neighborFinset a ⊆ B := fun b hb => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbS => ?_⟩
            exact (G.isIndepSet_iff.mp hInd) (Finset.mem_filter.mp ha).2 hbS
              (fun h => C_spec.ne_of_adj ((mem_nb (G := C_spec)).mp hb) (Subtype.ext h))
              ((mem_nb (G := C_spec)).mp hb)
          rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree]
          exact hreg a
        rw [Finset.sum_congr rfl hi, Finset.sum_const, smul_eq_mul, mul_comm]
      have hRB : ∑ b ∈ B, (C_spec.neighborFinset b ∩ A).card ≤ 2 * B.card := by
        calc ∑ b ∈ B, (C_spec.neighborFinset b ∩ A).card
            ≤ ∑ b ∈ B, (C_spec.neighborFinset b).card :=
              Finset.sum_le_sum fun b _ => Finset.card_le_card Finset.inter_subset_left
          _ = ∑ _b ∈ B, 2 := Finset.sum_congr rfl fun b _ => by
              rw [SimpleGraph.card_neighborFinset_eq_degree]
              exact hreg b
          _ = 2 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hAB_le : A.card ≤ B.card := by omega
      have hA_eq : A.card = (S ∩ X).card := Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_inter.mp hx).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hx).1⟩, rfl⟩)
      have hB_eq : B.card = (X \ S).card := Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_sdiff.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x, (Finset.mem_sdiff.mp hx).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, rfl⟩)
      have hsum_X : (S ∩ X).card + (X \ S).card = X.card := by
        rw [Finset.inter_comm]
        have := Finset.card_sdiff_add_card_inter X S
        omega
      rw [Nat.odd_iff] at hodd
      omega
    have hwitness : ∀ v : V, G.degree v = 1 →
        ∃ S : Finset V, G.IsIndepDominating (S : Set V) ∧ S.card = (3 * X.card + 1) / 2 ∧
          v ∈ S ∧ ∀ z : V, z ≠ v → z ∈ S ∨ ∃ y ∈ S, y ≠ v ∧ G.Adj z y := by
      intro v hv_deg
      have hv_nC : ¬ InCycle G v := fun hvc => by
        have := hSp.2.1 v hvc; omega
      obtain ⟨w₀, ⟨hw0X, hvw0⟩, _⟩ := hleaf_uniq v hv_nC
      have hodd' : Odd (Fintype.card (X : Set V)) := by
        change Odd (Fintype.card ↥X); rw [Fintype.card_coe X]; exact hodd
      have h3' : 3 ≤ Fintype.card (X : Set V) := by
        change 3 ≤ Fintype.card ↥X; rw [Fintype.card_coe X]; exact h3
      obtain ⟨u₁, S_sub, hdomC, _, hw0_nS, _, hS_ind_C, hS_odd_eq⟩ :=
        card_colorClass_eq_of_oddCycle_del C_spec hC_conn hodd' h3' hreg ⟨w₀, hw0X⟩
      let SX : Finset V := S_sub.image Subtype.val
      have hSX_sub : SX ⊆ X := fun a ha => by
        obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha; exact a'.2
      have hSX_ind : G.IsIndepSet (SX : Set V) := by
        rw [G.isIndepSet_iff]
        intro a ha b hb _ hadj
        simp only [SX, Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
        obtain ⟨a', ha', rfl⟩ := ha
        obtain ⟨b', hb', rfl⟩ := hb
        exact (C_spec.isIndepSet_iff.mp hS_ind_C) ha' hb'
          (fun h => G.ne_of_adj hadj (congrArg Subtype.val h)) hadj
      have hSX_dom : ∀ x ∈ X \ SX, ∃ u ∈ SX, G.Adj x u := fun x hx => by
        have hxX := (Finset.mem_sdiff.mp hx).1
        have hx_nS : ⟨x, hxX⟩ ∉ S_sub := fun h =>
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_image.mpr ⟨_, h, rfl⟩)
        obtain ⟨y, hy, hxy⟩ := hdomC ⟨x, hxX⟩ hx_nS
        exact ⟨y.1, Finset.mem_image.mpr ⟨y, hy, rfl⟩, hxy⟩
      have hbuild := hbuild_IDS SX hSX_sub hSX_ind hSX_dom v hv_deg fun x hx hvx => by
        obtain ⟨w, ⟨_, _⟩, huniq⟩ := hleaf_uniq v hv_nC
        have hxw0 : x = w₀ := (huniq x ⟨hx, hvx⟩).trans (huniq w₀ ⟨hw0X, hvw0⟩).symm
        simp only [SX, Finset.mem_image, not_exists, not_and]
        intro a ha heq
        have ha_eq : a = ⟨w₀, hw0X⟩ := Subtype.ext (heq.trans hxw0)
        rw [ha_eq] at ha
        exact hw0_nS ha
      have hSX_card : SX.card = S_sub.card := Finset.card_image_of_injective _ Subtype.val_injective
      have hXSX_card : (X \ SX).card = X.card - SX.card :=
        by rw [Finset.card_sdiff_of_subset hSX_sub]
      have hX_coe : Fintype.card (X : Set V) = X.card := Fintype.card_coe X
      refine ⟨_, hbuild.1, ?_, hbuild.2.2.1, hbuild.2.2.2⟩
      rw [hbuild.2.1, hXSX_card, hSX_card]
      omega
    have hex_leaf : ∃ v : V, G.degree v = 1 := by
      have hpos_out : 0 < ((G.neighborFinset x₀).filter fun y => ¬ InCycle G y).card := by
        rw [hr_out x₀ hx₀]; omega
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos_out
      exact ⟨v, hleaf_deg v (Finset.mem_filter.mp hv).2⟩
    obtain ⟨v₀, hv0⟩ := hex_leaf
    obtain ⟨S₀, hS0_id, hS0_card, _, _⟩ := hwitness v₀ hv0
    have hup := indepDominationNumber_le_of_isIndepDominating G hS0_id.1 hS0_id.2
    have hD_eq : G.indepDominationNumber = (3 * X.card + 1) / 2 :=
      le_antisymm (hS0_card ▸ hup) hlow
    have hcard_eq : Fintype.card V = 3 * X.card := by rw [hcardV]; ring
    rw [Nat.odd_iff] at hodd
    refine ⟨?_, ?_⟩
    · rw [hD_eq, hcard_eq]
      have h8 : 4 ^ 2 / 4 + 4 = 8 := by decide
      have h4 : 4 ^ 2 / 4 = 4 := by decide
      rw [h8, h4]
      omega
    · intro v hv_deg
      obtain ⟨S, hS_id, hS_card, hvS, hdom⟩ := hwitness v hv_deg
      exact ⟨S, ⟨hS_id.1, hS_id.2, hS_card.trans hD_eq.symm⟩, hvS, hdom⟩

end SingleComponentSpecial

section PropSpecial

private theorem prop_special_aux : ∀ (n : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (hΔ : 4 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V ≤ n → IsDeltaSpecial Δ G →
    (Δ ^ 2 / 4 + Δ) * G.indepDominationNumber = (Δ ^ 2 / 4) * Fintype.card V + Δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ Δ hΔ G _ hm hSp
    let X : Finset V := Finset.univ.filter (InCycle G)
    by_cases hX_emp : X = ∅
    · have hnoC : ∀ v : V, ¬ InCycle G v := fun v hv => by
        have : v ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        rw [hX_emp] at this; simp at this
      obtain ⟨hV1, hD1⟩ := special_of_no_cycles hSp hnoC
      rw [hV1, hD1]; ring
    · have hX_ne : X.Nonempty := Finset.ne_empty_iff_nonempty.mp hX_emp
      let GX := G.induce ({v : V | InCycle G v} : Set V)
      by_cases hGX_conn : GX.Connected
      · exact (special_single_component_prop hΔ G hSp hX_ne hGX_conn).1
      · -- `GX` has at least two components; choose minimum non-cycle cut `(v, F)`!
        let SpecialCut : V → Finset V → Prop := fun v F =>
          ¬ InCycle G v ∧ v ∉ F ∧ F.Nonempty ∧ (∃ u : V, u ≠ v ∧ u ∉ F) ∧
            (∀ a ∈ F, ∀ b : V, b ≠ v → G.Adj a b → b ∈ F) ∧
            (G.induce (F : Set V)).Connected
        have hex_cut : ∃ (v : V) (F : Finset V), SpecialCut v F := by
          obtain ⟨x₀, hx₀⟩ := hX_ne
          let c₀ := GX.connectedComponentMk ⟨x₀, (Finset.mem_filter.mp hx₀).2⟩
          let C₀ : Finset V := X.filter fun x =>
            ∃ hx : InCycle G x, GX.connectedComponentMk ⟨x, hx⟩ = c₀
          let C₁ : Finset V := X \ C₀
          have hC0_ne : C₀.Nonempty :=
            ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, (Finset.mem_filter.mp hx₀).2, rfl⟩⟩
          have hC1_ne : C₁.Nonempty := by
            by_contra h0
            rw [Finset.not_nonempty_iff_eq_empty] at h0
            apply hGX_conn
            have hall : ∀ a : {v : V | InCycle G v}, GX.connectedComponentMk a = c₀ := fun a => by
              by_contra hne
              have haX : a.1 ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
              have ha_nin : a.1 ∉ C₀ := fun ha0 => by
                obtain ⟨_, hca⟩ := (Finset.mem_filter.mp ha0).2
                exact hne hca
              have : a.1 ∈ C₁ := Finset.mem_sdiff.mpr ⟨haX, ha_nin⟩
              rw [h0] at this; simp at this
            exact
              { preconnected := fun a b => ConnectedComponent.exact ((hall a).trans (hall b).symm)
                nonempty := ⟨⟨x₀, (Finset.mem_filter.mp hx₀).2⟩⟩ }
          -- Shortest walk in `G` from `C₀` to `C₁` has length `≥ 2`; wait: first edge leaving `C₀` enters `v ∉ X`,
          -- and NEXT vertex MUST lie in `X \ C₀` (`C₁`), giving `(c_prev, v, c_next)` with `¬ InCycle G v`!
          let pairs := C₀ ×ˢ C₁
          have hpairs_ne : pairs.Nonempty := hC0_ne.product hC1_ne
          obtain ⟨⟨a₀, b₀⟩, hab_mem, hmin_dist⟩ :=
            pairs.exists_min_image (fun p => G.dist p.1 p.2) hpairs_ne
          have ha0 : a₀ ∈ C₀ := (Finset.mem_product.mp hab_mem).1
          have hb0 : b₀ ∈ C₁ := (Finset.mem_product.mp hab_mem).2
          obtain ⟨q, hq_path, hq_len⟩ := hSp.1.exists_path_of_dist a₀ b₀
          have ha0_ne_b0 : a₀ ≠ b₀ := fun heq => (Finset.mem_sdiff.mp hb0).2 (heq ▸ ha0)
          have ha0_nadj_b0 : ¬ G.Adj a₀ b₀ := fun hadj => by
            have hb_X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb0).1).2
            obtain ⟨ha_X, ha_c⟩ := (Finset.mem_filter.mp ha0).2
            have hc_eq := (ConnectedComponent.connectedComponentMk_eq_of_adj
              (show GX.Adj ⟨a₀, ha_X⟩ ⟨b₀, hb_X⟩ from hadj)).symm.trans ha_c
            exact (Finset.mem_sdiff.mp hb0).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp hb0).1, hb_X, hc_eq⟩)
          have hdist_ge2 : 2 ≤ G.dist a₀ b₀ := by
            have h0 : G.dist a₀ b₀ ≠ 0 := fun h =>
              ha0_ne_b0 ((SimpleGraph.Connected.dist_eq_zero_iff hSp.1).mp h)
            have h1 : G.dist a₀ b₀ ≠ 1 := fun h =>
              ha0_nadj_b0 (SimpleGraph.dist_eq_one_iff_adj.mp h)
            omega
          have hq2 : 2 ≤ q.length := by omega
          rcases q with _ | @⟨_, v, _, hav, q1⟩
          · simp at hq2
          · rcases q1 with _ | @⟨_, c, _, hvc, q2⟩
            · simp at hq2
            · -- `v` cannot be in `X` (`v ∈ C₀` contradicts `hmin_dist`; `v ∈ C₁` contradicts `hmin_dist`!)
              have hv_nC : ¬ InCycle G v := by
                intro hvC
                by_cases hv0 : v ∈ C₀
                · have hle := hmin_dist (v, b₀) (Finset.mem_product.mpr ⟨hv0, hb0⟩)
                  have hrem : G.dist v b₀ ≤ (Walk.cons hvc q2).length := dist_le _
                  simp only [Walk.length_cons] at hq_len hrem
                  dsimp only at hle
                  omega
                · have hvX : v ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvC⟩
                  have hv1 : v ∈ C₁ := Finset.mem_sdiff.mpr ⟨hvX, hv0⟩
                  have hle := hmin_dist (a₀, v) (Finset.mem_product.mpr ⟨ha0, hv1⟩)
                  have h1 : G.dist a₀ v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hav
                  dsimp only at hle
                  omega
              have ha_ne_c : a₀ ≠ c := by
                intro rfl
                have hnd := hq_path.support_nodup
                simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr (Walk.start_mem_support q2))
              let Hv := G.induce ({x : V | x ≠ v} : Set V)
              have hnotreach := not_reachable_avoid_of_not_inCycle hv_nC hav.symm hvc ha_ne_c
              let ca := Hv.connectedComponentMk ⟨a₀, hav.ne⟩
              let F₀ : Finset V := Finset.univ.filter fun x =>
                ∃ hx : x ≠ v, Hv.connectedComponentMk ⟨x, hx⟩ = ca
              refine ⟨v, F₀, hv_nC, ?_, ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav.ne, rfl⟩⟩,
                ⟨c, hvc.ne', fun hcF => by
                  obtain ⟨_, hc_eq⟩ := (Finset.mem_filter.mp hcF).2
                  exact hnotreach (ConnectedComponent.exact hc_eq.symm)⟩, ?_, ?_⟩
              · simp [F₀]
              · intro a haF b hbv hab
                obtain ⟨ha_v, ha_c⟩ := (Finset.mem_filter.mp haF).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv,
                  (ConnectedComponent.connectedComponentMk_eq_of_adj
                    (show Hv.Adj ⟨a, ha_v⟩ ⟨b, hbv⟩ from hab)).symm.trans ha_c⟩
              · have hreach : ∀ x y : (F₀ : Set V), (G.induce (F₀ : Set V)).Reachable x y := fun x y => by
                  obtain ⟨hx_v, hx_c⟩ := (Finset.mem_filter.mp x.2).2
                  obtain ⟨hy_v, hy_c⟩ := (Finset.mem_filter.mp y.2).2
                  obtain ⟨p⟩ := ConnectedComponent.exact (hx_c.trans hy_c.symm)
                  have liftF : ∀ {s t : {z : V | z ≠ v}} (r : Hv.Walk s t)
                      (hs : Hv.connectedComponentMk s = ca)
                      (ht : Hv.connectedComponentMk t = ca),
                      (G.induce (F₀ : Set V)).Reachable
                        ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, hs⟩⟩
                        ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2, ht⟩⟩ := by
                    intro s t r
                    induction r with
                    | nil =>
                      intro _ _
                      exact Reachable.refl _
                    | @cons a b d hab _ ihr =>
                      intro ha hd
                      have hb : Hv.connectedComponentMk b = ca :=
                        (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm.trans ha
                      exact (show (G.induce (F₀ : Set V)).Adj
                        ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, ha⟩⟩
                        ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2, hb⟩⟩ from hab).reachable.trans (ihr hb hd)
                  exact liftF p hx_c hy_c
                exact { preconnected := hreach, nonempty := ⟨⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hav.ne, rfl⟩⟩⟩ }
        -- Minimize `F.card` among all `SpecialCut v F`
        let cands := Finset.univ.filter fun F : Finset V => ∃ v, SpecialCut v F
        have hcands_ne : cands.Nonempty := by
          obtain ⟨v, F, hSC⟩ := hex_cut
          exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hSC⟩⟩
        obtain ⟨F, hF_mem, hF_min⟩ := cands.exists_min_image Finset.card hcands_ne
        obtain ⟨v, hv_nC, hvF, hF_ne, ⟨u_out, hu_v, hu_F⟩, hF_closed, hF_conn⟩ :=
          (Finset.mem_filter.mp hF_mem).2
        -- Partition `V` at `v` into `V₁ = Finset.univ \ F` and `V₂ = insert v F`
        let V₁ : Finset V := Finset.univ \ F
        let V₂ : Finset V := insert v F
        let G₁ := G.induce (V₁ : Set V)
        let G₂ := G.induce (V₂ : Set V)
        have hv1 : v ∈ V₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvF⟩
        have hv2 : v ∈ V₂ := Finset.mem_insert_self _ _
        have hinter : V₁ ∩ V₂ = {v} := by
          ext a
          simp only [V₁, V₂, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          by_cases ha : a = v <;> simp [ha, hvF]
        have huniv : V₁ ∪ V₂ = Finset.univ := by
          ext a
          simp only [V₁, V₂, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert]
          tauto
        have hnoedge : ∀ a ∈ V₁, ∀ b ∈ V₂, G.Adj a b → a = v ∨ b = v := by
          intro a ha1 b hb2 hab
          rw [Finset.mem_sdiff] at ha1
          rw [Finset.mem_insert] at hb2
          rcases hb2 with rfl | hbF
          · exact Or.inr rfl
          · by_contra hne
            push Not at hne
            exact ha1.2 (hF_closed b hbF a hne.1 hab.symm)
        have hV1_closed : ∀ a ∈ (V₁ : Set V), a ≠ v → ∀ b : V, G.Adj a b → b ∈ (V₁ : Set V) := by
          intro a ha hav b hab
          rw [Finset.mem_coe, Finset.mem_sdiff] at ha ⊢
          refine ⟨Finset.mem_univ _, fun hbF => ?_⟩
          exact ha.2 (hF_closed b hbF a hav hab.symm)
        have hV2_closed : ∀ a ∈ (V₂ : Set V), a ≠ v → ∀ b : V, G.Adj a b → b ∈ (V₂ : Set V) := by
          intro a ha hav b hab
          rw [Finset.mem_coe, Finset.mem_insert] at ha ⊢
          rcases ha with rfl | haF
          · exact (hav rfl).elim
          · by_cases hbv : b = v
            · left; exact hbv
            · right; exact hF_closed a haF b hbv hab
        have hInC1 := inCycle_induce_of_closed v hv_nC (V₁ : Set V) hv1 hV1_closed
        have hInC2 := inCycle_induce_of_closed v hv_nC (V₂ : Set V) hv2 hV2_closed
        -- Prove `G₁.Connected`, `G₂.Connected`, and `IsDeltaSpecial Δ G₁`, `IsDeltaSpecial Δ G₂`
        have hG1_conn : G₁.Connected := by
          have hreach : ∀ a b : (V₁ : Set V), G₁.Reachable a b := fun a b => by
            obtain ⟨q⟩ := hSp.1.preconnected a.1 b.1
            have hportal : ∀ x ∈ (Finset.univ : Finset V), x ∉ V₁ → ∀ y ∈ V₁, G.Adj x y → y = v := by
              intro x _ hx1 y hy1 hxy
              by_contra hyv
              have hxF : x ∈ F := by by_contra h; exact hx1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
              exact (Finset.mem_sdiff.mp hy1).2 (hF_closed x hxF y hyv hxy)
            have qU : (G.induce ((Finset.univ : Finset V) : Set V)).Walk
                ⟨a.1, Finset.mem_univ _⟩ ⟨b.1, Finset.mem_univ _⟩ :=
              q.map ({ toFun := fun z => ⟨z, Finset.mem_univ _⟩, map_rel' := fun h => h } :
                G →g G.induce ((Finset.univ : Finset V) : Set V))
            exact reachable_induce_of_portal G V₁ Finset.univ v (Finset.subset_univ _) hv1 hportal
              qU (le_refl _) a.2 b.2
          exact { preconnected := hreach, nonempty := ⟨⟨v, hv1⟩⟩ }
        have hG2_conn : G₂.Connected := by
          obtain ⟨a₀, ha0F, hva0⟩ := exists_adj_in_cut_side G hSp.1 v F hF_ne hvF hF_closed
          have hreach_v : ∀ x : (V₂ : Set V), G₂.Reachable x ⟨v, hv2⟩ := fun x => by
            rcases Finset.mem_insert.mp x.2 with hxv | hxF
            · exact (show x = ⟨v, hv2⟩ from Subtype.ext hxv) ▸ Reachable.refl _
            · have hr := reachable_induce_mono G (Finset.subset_insert v F) hxF ha0F
                (hF_conn.preconnected ⟨x.1, hxF⟩ ⟨a₀, ha0F⟩)
              exact hr.trans (show G₂.Adj ⟨a₀, Finset.mem_insert_of_mem ha0F⟩ ⟨v, hv2⟩ from hva0.symm).reachable
          exact { preconnected := fun a b => (hreach_v a).trans (hreach_v b).symm, nonempty := ⟨⟨v, hv2⟩⟩ }
        -- Helper proving `IsDeltaSpecial Δ (G.induce (A : Set V))` from `hA_conn`, `hA_closed`, `hInCA`!
        have hSp_of_block : ∀ (A : Finset V),
            (G.induce (A : Set V)).Connected → (hvA : v ∈ A) →
            (∀ a ∈ (A : Set V), a ≠ v → ∀ b : V, G.Adj a b → b ∈ (A : Set V)) →
            (∀ x : (A : Set V), InCycle (G.induce (A : Set V)) x ↔ InCycle G x.1) →
            IsDeltaSpecial Δ (G.induce (A : Set V)) := by
          intro A hGA_conn hvA hA_closed hInCA
          refine ⟨hGA_conn, ?_, ?_, ?_⟩
          · intro x hx
            have hxC := (hInCA x).mp hx
            have hx_ne_v : x.1 ≠ v := fun heq => hv_nC (heq ▸ hxC)
            rw [← hSp.2.1 x.1 hxC, ← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun w _ => w.1)
              (fun w hw => (G.mem_neighborFinset x.1 w.1).mpr
                ((SimpleGraph.mem_neighborFinset (G.induce (A : Set V)) x w).mp hw))
              (fun _ _ _ _ h => Subtype.ext h)
              (fun w hw => ⟨⟨w, hA_closed x.1 x.2 hx_ne_v w ((G.mem_neighborFinset x.1 w).mp hw)⟩,
                (SimpleGraph.mem_neighborFinset (G.induce (A : Set V)) x _).mpr
                  ((G.mem_neighborFinset x.1 w).mp hw), rfl⟩)
          · intro a b hab
            rcases hSp.2.2.1 a.1 b.1 hab with ha | hb
            · exact Or.inl ((hInCA a).mpr ha)
            · exact Or.inr ((hInCA b).mpr hb)
          · -- Show every component `cA` of `G_A[X_A]` maps bijectively onto a component `cG` of `G[X]`!
            intro cA
            let G_A := G.induce (A : Set V)
            let X_A : Set (A : Set V) := {x : (A : Set V) | InCycle G_A x}
            obtain ⟨x₀, hx0⟩ := cA.exists_rep
            have hx0G : InCycle G x₀.1.1 := (hInCA x₀.1).mp x₀.2
            let cG := GX.connectedComponentMk ⟨x₀.1.1, hx0G⟩
            have hC_A_card : ∀ (C_A : Finset (A : Set V)),
                C_A = (Finset.univ.filter fun w : (A : Set V) =>
                  ∃ hw : InCycle G_A w, (G_A.induce X_A).connectedComponentMk ⟨w, hw⟩ = cA) →
                let C_G : Finset V := Finset.univ.filter fun w : V =>
                  ∃ hw : InCycle G w, GX.connectedComponentMk ⟨w, hw⟩ = cG
                C_A.image Subtype.val = C_G := by
              intro C_A hCA_def C_G
              have hCG_in_A : ∀ w : V, w ∈ C_G → w ∈ A := fun w hw => by
                obtain ⟨hwG, hwc⟩ := (Finset.mem_filter.mp hw).2
                obtain ⟨q⟩ := ConnectedComponent.exact
                  (hwc.trans (show GX.connectedComponentMk ⟨x₀.1.1, hx0G⟩ = cG from rfl).symm)
                have liftA : ∀ {s t : {z : V | InCycle G z}} (r : GX.Walk s t),
                    t.1 ∈ A → s.1 ∈ A := by
                  intro s t r htA
                  induction r with
                  | nil => exact htA
                  | @cons a b d hab _ ihr =>
                    have hbA := ihr htA
                    have hb_ne_v : b.1 ≠ v := fun heq => hv_nC (heq ▸ b.2)
                    exact hA_closed b.1 hbA hb_ne_v a.1 hab.symm
                exact liftA q x₀.1.2
              ext w
              rw [hCA_def, Finset.mem_image]
              constructor
              · rintro ⟨w', hw', rfl⟩
                obtain ⟨hwA, hw_c⟩ := (Finset.mem_filter.mp hw').2
                have hwG := (hInCA w').mp hwA
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwG, ConnectedComponent.eq.mpr ?_⟩
                obtain ⟨q⟩ := ConnectedComponent.exact (hw_c.trans hx0.symm)
                let phi : G_A.induce X_A →g GX :=
                  { toFun := fun z => ⟨z.1.1, (hInCA z.1).mp z.2⟩
                    map_rel' := fun h => h }
                exact ⟨q.map phi⟩
              · intro hw
                have hwA : w ∈ A := hCG_in_A w hw
                obtain ⟨hwG, hw_c⟩ := (Finset.mem_filter.mp hw).2
                have hw_inA := (hInCA ⟨w, hwA⟩).mpr hwG
                refine ⟨⟨w, hwA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_inA, ?_⟩, rfl⟩
                rw [← hx0]
                apply ConnectedComponent.eq.mpr
                obtain ⟨q⟩ := ConnectedComponent.exact hw_c
                have hq_inA : ∀ {s t : {z : V | InCycle G z}} (r : GX.Walk s t)
                    (ht : t.1 ∈ A), ∃ hs : s.1 ∈ A, (G_A.induce X_A).Reachable
                      ⟨⟨s.1, hs⟩, (hInCA ⟨s.1, hs⟩).mpr s.2⟩
                      ⟨⟨t.1, ht⟩, (hInCA ⟨t.1, ht⟩).mpr t.2⟩ := by
                  intro s t r
                  induction r with
                  | nil => intro ht; exact ⟨ht, Reachable.refl _⟩
                  | @cons a b d hab _ ihr =>
                    intro hd
                    obtain ⟨hbA, hrec⟩ := ihr hd
                    have hb_ne_v : b.1 ≠ v := fun heq => hv_nC (heq ▸ b.2)
                    have haA : a.1 ∈ A := hA_closed b.1 hbA hb_ne_v a.1 hab.symm
                    refine ⟨haA, (show (G_A.induce X_A).Adj
                      ⟨⟨a.1, haA⟩, (hInCA ⟨a.1, haA⟩).mpr a.2⟩
                      ⟨⟨b.1, hbA⟩, (hInCA ⟨b.1, hbA⟩).mpr b.2⟩ from hab).reachable.trans hrec⟩
                exact (hq_inA q x₀.1.2).2
            set C_A := Finset.univ.filter fun w : (A : Set V) =>
              ∃ hw : InCycle G_A w, (G_A.induce X_A).connectedComponentMk ⟨w, hw⟩ = cA
            set C_G := Finset.univ.filter fun w : V =>
              ∃ hw : InCycle G w, GX.connectedComponentMk ⟨w, hw⟩ = cG
            have himg_eq : C_A.image Subtype.val = C_G := hC_A_card C_A rfl
            have hC_card : C_A.card = C_G.card := by
              rw [← himg_eq, Finset.card_image_of_injective _ Subtype.val_injective]
            rcases hSp.2.2.2 cG with ⟨hcG, hcliq⟩ | ⟨hcG, hcliq⟩ | ⟨rfl, hodd, h3, hreg⟩
            · left
              refine ⟨hC_card.trans hcG, fun a ha b hb hab => ?_⟩
              have haG : a.1 ∈ C_G := by rw [← himg_eq]; exact Finset.mem_image_of_mem _ ha
              have hbG : b.1 ∈ C_G := by rw [← himg_eq]; exact Finset.mem_image_of_mem _ hb
              exact hcliq a.1 haG b.1 hbG (fun h => hab (Subtype.ext h))
            · right; left
              refine ⟨hC_card.trans hcG, fun a ha b hb hab => ?_⟩
              have haG : a.1 ∈ C_G := by rw [← himg_eq]; exact Finset.mem_image_of_mem _ ha
              have hbG : b.1 ∈ C_G := by rw [← himg_eq]; exact Finset.mem_image_of_mem _ hb
              exact hcliq a.1 haG b.1 hbG (fun h => hab (Subtype.ext h))
            · right; right
              refine ⟨rfl, ?_, ?_, fun a ha => ?_⟩
              · rw [hC_card]; exact hodd
              · rw [hC_card]; exact h3
              · have haG : a.1 ∈ C_G := by rw [← himg_eq]; exact Finset.mem_image_of_mem _ ha
                have ha_ne_v : a.1 ≠ v := fun heq => hv_nC (heq ▸ (Finset.mem_filter.mp haG).2.1)
                rw [← hreg a.1 haG]
                refine Finset.card_bij (fun w _ => w.1)
                  (fun w hw => by
                    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
                    exact ⟨hw.1, (hInCA w).mp hw.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h)
                  (fun w hw => by
                    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
                    have hwA := hA_closed a.1 a.2 ha_ne_v w hw.1
                    exact ⟨⟨w, hwA⟩, Finset.mem_filter.mpr
                      ⟨(SimpleGraph.mem_neighborFinset (G.induce (A : Set V)) a _).mpr hw.1,
                        (hInCA _).mpr hw.2⟩, rfl⟩)
        have hSp1 := hSp_of_block V₁ hG1_conn hv1 hV1_closed hInC1
        have hSp2 := hSp_of_block V₂ hG2_conn hv2 hV2_closed hInC2
        have hcard1_lt : Fintype.card (V₁ : Set V) < Fintype.card V := by
          change Fintype.card ↥V₁ < Fintype.card V
          rw [Fintype.card_coe V₁, Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ]
          have hposF := Finset.card_pos.mpr hF_ne
          have hleF := Finset.card_le_univ F
          omega
        have hcard2_lt : Fintype.card (V₂ : Set V) < Fintype.card V := by
          change Fintype.card ↥V₂ < Fintype.card V
          rw [Fintype.card_coe V₂]
          have hsub : V₂ ⊆ Finset.univ.erase u_out := fun a ha => by
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro rfl
            rcases Finset.mem_insert.mp ha with rfl | huF'
            · exact hu_v rfl
            · exact hu_F huF'
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ u_out), Finset.card_univ] at hc
          have hposV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u_out⟩
          omega
        have hIH1 := ih (Fintype.card (V₁ : Set V)) (by omega) hΔ G₁ (le_refl _) hSp1
        -- Show `G₂[X₂]` is nonempty and connected, and `G₂.degree ⟨v, hv2⟩ = 1`!
        have hv_deg_G2 : G₂.degree ⟨v, hv2⟩ = 1 := by
          obtain ⟨a₀, ha0F, hva0⟩ := exists_adj_in_cut_side G hSp.1 v F hF_ne hvF hF_closed
          have hcard_le1 := card_nbr_inter_le_one_of_not_inCycle G v hv_nC F hF_conn hvF
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have heq : (G₂.neighborFinset ⟨v, hv2⟩).image Subtype.val = G.neighborFinset v ∩ F := by
            ext b
            simp only [Finset.mem_image, Finset.mem_inter, mem_nb]
            constructor
            · rintro ⟨⟨b, hb2⟩, hvb, rfl⟩
              rcases Finset.mem_insert.mp hb2 with rfl | hbF
              · exact (G.ne_of_adj hvb rfl).elim
              · exact ⟨hvb, hbF⟩
            · rintro ⟨hvb, hbF⟩
              exact ⟨⟨b, Finset.mem_insert_of_mem hbF⟩, hvb, rfl⟩
          have hc := congrArg Finset.card heq
          rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
          have hge1 : 1 ≤ (G.neighborFinset v ∩ F).card :=
            Finset.card_pos.mpr ⟨a₀, Finset.mem_inter.mpr ⟨(mem_nb (G := G)).mpr hva0, ha0F⟩⟩
          omega
        have hX2_ne : (Finset.univ.filter (InCycle G₂)).Nonempty := by
          obtain ⟨a₀, ha0F, hva0⟩ := exists_adj_in_cut_side G hSp.1 v F hF_ne hvF hF_closed
          rcases hSp.2.2.1 v a₀ hva0 with hvc | ha0c
          · exact (hv_nC hvc).elim
          · exact ⟨⟨a₀, Finset.mem_insert_of_mem ha0F⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (hInC2 ⟨a₀, Finset.mem_insert_of_mem ha0F⟩).mpr ha0c⟩⟩
        have hX2_conn : (G₂.induce ({x : (V₂ : Set V) | InCycle G₂ x} : Set (V₂ : Set V))).Connected := by
          let GX2 := G₂.induce ({x : (V₂ : Set V) | InCycle G₂ x} : Set (V₂ : Set V))
          by_contra hnot
          obtain ⟨x₀, hx0⟩ := hX2_ne
          let c₀ := GX2.connectedComponentMk ⟨x₀, (Finset.mem_filter.mp hx0).2⟩
          let C₀ : Finset (V₂ : Set V) := (Finset.univ.filter (InCycle G₂)).filter fun x =>
            ∃ hx : InCycle G₂ x, GX2.connectedComponentMk ⟨x, hx⟩ = c₀
          let C₁ : Finset (V₂ : Set V) := Finset.univ.filter (InCycle G₂) \ C₀
          have hC0_ne : C₀.Nonempty :=
            ⟨x₀, Finset.mem_filter.mpr ⟨hx0, (Finset.mem_filter.mp hx0).2, rfl⟩⟩
          have hC1_ne : C₁.Nonempty := by
            by_contra h0
            rw [Finset.not_nonempty_iff_eq_empty] at h0
            apply hnot
            have hall : ∀ a : {x : (V₂ : Set V) | InCycle G₂ x}, GX2.connectedComponentMk a = c₀ := fun a => by
              by_contra hne
              have haX : a.1 ∈ Finset.univ.filter (InCycle G₂) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
              have : a.1 ∈ C₁ := Finset.mem_sdiff.mpr ⟨haX, fun h => by
                obtain ⟨_, hca⟩ := (Finset.mem_filter.mp h).2; exact hne hca⟩
              rw [h0] at this; simp at this
            exact { preconnected := fun a b => ConnectedComponent.exact ((hall a).trans (hall b).symm),
                    nonempty := ⟨⟨x₀, (Finset.mem_filter.mp hx0).2⟩⟩ }
          let pairs := C₀ ×ˢ C₁
          have hpairs_ne : pairs.Nonempty := hC0_ne.product hC1_ne
          obtain ⟨⟨a₀, b₀⟩, hab_mem, hmin_dist⟩ :=
            pairs.exists_min_image (fun p => G₂.dist p.1 p.2) hpairs_ne
          have ha0 := (Finset.mem_product.mp hab_mem).1
          have hb0 := (Finset.mem_product.mp hab_mem).2
          obtain ⟨q, hq_path, hq_len⟩ := hG2_conn.exists_path_of_dist a₀ b₀
          have ha0_ne_b0 : a₀ ≠ b₀ := fun heq => (Finset.mem_sdiff.mp hb0).2 (heq ▸ ha0)
          have ha0_nadj_b0 : ¬ G₂.Adj a₀ b₀ := fun hadj => by
            have hb_X := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb0).1).2
            obtain ⟨ha_X, ha_c⟩ := (Finset.mem_filter.mp ha0).2
            have hc_eq := (ConnectedComponent.connectedComponentMk_eq_of_adj
              (show GX2.Adj ⟨a₀, ha_X⟩ ⟨b₀, hb_X⟩ from hadj)).symm.trans ha_c
            exact (Finset.mem_sdiff.mp hb0).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp hb0).1, hb_X, hc_eq⟩)
          have hdist_ge2 : 2 ≤ G₂.dist a₀ b₀ := by
            have h0 : G₂.dist a₀ b₀ ≠ 0 := fun h =>
              ha0_ne_b0 ((SimpleGraph.Connected.dist_eq_zero_iff hG2_conn).mp h)
            have h1 : G₂.dist a₀ b₀ ≠ 1 := fun h =>
              ha0_nadj_b0 (SimpleGraph.dist_eq_one_iff_adj.mp h)
            omega
          have hq2 : 2 ≤ q.length := by omega
          rcases q with _ | @⟨_, w, _, haw, q1⟩
          · simp at hq2
          · rcases q1 with _ | @⟨_, c, _, hwc, q2⟩
            · simp at hq2
            · have hw_nC : ¬ InCycle G₂ w := by
                intro hwC
                by_cases hw0 : w ∈ C₀
                · have hle := hmin_dist (w, b₀) (Finset.mem_product.mpr ⟨hw0, hb0⟩)
                  have hlt : G₂.dist w b₀ ≤ (Walk.cons hwc q2).length := dist_le (Walk.cons hwc q2)
                  dsimp only at hle
                  simp only [Walk.length_cons] at hq_len hlt
                  omega
                · have hwX : w ∈ Finset.univ.filter (InCycle G₂) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwC⟩
                  have hw1 : w ∈ C₁ := Finset.mem_sdiff.mpr ⟨hwX, hw0⟩
                  have hle := hmin_dist (a₀, w) (Finset.mem_product.mpr ⟨ha0, hw1⟩)
                  dsimp only at hle
                  have h1 : G₂.dist a₀ w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr haw
                  omega
              have ha_ne_c : a₀ ≠ c := by
                intro rfl
                have hnd := hq_path.support_nodup
                simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
                exact hnd.1 (Or.inr (Walk.start_mem_support q2))
              have hw_ne_v : w ≠ ⟨v, hv2⟩ := by
                intro hwv
                subst hwv
                rw [← SimpleGraph.card_neighborFinset_eq_degree] at hv_deg_G2
                have hsub : ({a₀, c} : Finset (V₂ : Set V)) ⊆ G₂.neighborFinset ⟨v, hv2⟩ := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact (mem_nb (G := G₂)).mpr haw.symm
                  · exact (mem_nb (G := G₂)).mpr hwc
                have hc2 := Finset.card_le_card hsub
                rw [Finset.card_pair ha_ne_c, hv_deg_G2] at hc2
                omega
              have hw_in_F : w.1 ∈ F := by
                rcases Finset.mem_insert.mp w.2 with hwv | hwF
                · exact (hw_ne_v (Subtype.ext hwv)).elim
                · exact hwF
              -- Since `w ∈ F \ X` separates `a₀` from `c` in `G₂`, let `F_a` and `F_c` be their components in `F - w`;
              -- at least one avoids the unique neighbor of `v` in `F`, giving `SpecialCut w.1 F'` with `F'.card < F.card`!
              let Fw := F.erase w.1
              let HFw := G.induce (Fw : Set V)
              have ha0_C : InCycle G₂ a₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp ha0).1).2
              have ha0_ne_v : a₀ ≠ ⟨v, hv2⟩ := fun heq =>
                hv_nC ((hInC2 ⟨v, hv2⟩).mp (heq ▸ ha0_C))
              have hc_C : InCycle G₂ c :=
                (hSp2.2.2.1 w c hwc).elim (fun h => (hw_nC h).elim) id
              have hc_ne_v : c ≠ ⟨v, hv2⟩ := fun heq =>
                hv_nC ((hInC2 ⟨v, hv2⟩).mp (heq ▸ hc_C))
              have ha0_Fw : a₀.1 ∈ Fw := by
                have haF : a₀.1 ∈ F := (Finset.mem_insert.mp a₀.2).elim
                  (fun h => (ha0_ne_v (Subtype.ext h)).elim) id
                exact Finset.mem_erase.mpr ⟨fun h => haw.ne (Subtype.ext h), haF⟩
              have hc_Fw : c.1 ∈ Fw := by
                have hcF : c.1 ∈ F := (Finset.mem_insert.mp c.2).elim
                  (fun h => (hc_ne_v (Subtype.ext h)).elim) id
                exact Finset.mem_erase.mpr ⟨fun h => hwc.ne' (Subtype.ext h), hcF⟩
              have hnot_reach_Fw : ¬ HFw.Reachable ⟨a₀.1, ha0_Fw⟩ ⟨c.1, hc_Fw⟩ := by
                intro ⟨r⟩
                apply not_reachable_avoid_of_not_inCycle hw_nC haw.symm hwc ha_ne_c
                have hFw_sub : ∀ x ∈ Fw, x ∈ V₂ ∧ x ≠ w.1 := fun x hx =>
                  ⟨Finset.mem_insert_of_mem (Finset.erase_subset _ _ hx),
                   (Finset.mem_erase.mp hx).1⟩
                let phi : HFw →g G₂.induce {x : (V₂ : Set V) | x ≠ w} :=
                  { toFun := fun x => ⟨⟨x.1, (hFw_sub x.1 x.2).1⟩,
                      fun heq => (hFw_sub x.1 x.2).2 (congrArg Subtype.val heq)⟩
                    map_rel' := fun h => h }
                exact ⟨r.map phi⟩
              let mkComp : ∀ (x : V) (hx : x ∈ Fw), Finset V := fun x hx =>
                Fw.filter fun z => ∃ hz : z ∈ Fw, HFw.Reachable ⟨x, hx⟩ ⟨z, hz⟩
              let Fa := mkComp a₀.1 ha0_Fw
              let Fc := mkComp c.1 hc_Fw
              have hdisj_ac : Disjoint Fa Fc := by
                rw [Finset.disjoint_left]; intro z hza hzc
                obtain ⟨hz1, hra⟩ := (Finset.mem_filter.mp hza).2
                obtain ⟨hz2, hrc⟩ := (Finset.mem_filter.mp hzc).2
                have hz_eq : (⟨z, hz1⟩ : (Fw : Set V)) = ⟨z, hz2⟩ := rfl
                exact hnot_reach_Fw (hra.trans (hz_eq ▸ hrc.symm))
              have hv_not_both : ¬ ((∃ x ∈ Fa, G.Adj v x) ∧ (∃ y ∈ Fc, G.Adj v y)) := by
                rintro ⟨⟨x, hx, hvx⟩, ⟨y, hy, hvy⟩⟩
                have hne_xy : x ≠ y := fun h => (Finset.disjoint_left.mp hdisj_ac) hx (h ▸ hy)
                have hcard_le1 := card_nbr_inter_le_one_of_not_inCycle G v hv_nC F hF_conn hvF
                rw [Finset.card_le_one] at hcard_le1
                have hxF : x ∈ F := Finset.erase_subset _ _ (Finset.filter_subset _ _ hx)
                have hyF : y ∈ F := Finset.erase_subset _ _ (Finset.filter_subset _ _ hy)
                exact hne_xy (hcard_le1 _ (Finset.mem_inter.mpr ⟨(mem_nb (G := G)).mpr hvx, hxF⟩)
                  _ (Finset.mem_inter.mpr ⟨(mem_nb (G := G)).mpr hvy, hyF⟩))
              have hmk_cut : ∀ (s : V) (hs : s ∈ Fw), (∀ z ∈ mkComp s hs, ¬ G.Adj v z) →
                  SpecialCut w.1 (mkComp s hs) ∧ (mkComp s hs).card < F.card := fun s hs hno_v => by
                let K := mkComp s hs
                have hK_sub_Fw : K ⊆ Fw := Finset.filter_subset _ _
                refine ⟨⟨fun h => hw_nC ((hInC2 w).mpr h), fun hwK => (Finset.mem_erase.mp (hK_sub_Fw hwK)).1 rfl,
                  ⟨s, Finset.mem_filter.mpr ⟨hs, hs, Reachable.refl _⟩⟩,
                  ⟨v, fun heq => hw_ne_v (Subtype.ext heq.symm), fun hvK => hvF (Finset.erase_subset _ _ (hK_sub_Fw hvK))⟩,
                  ?_, ?_⟩, ?_⟩
                · intro a haK b hbw hab
                  have haFw := hK_sub_Fw haK
                  have haF := Finset.erase_subset _ _ haFw
                  have hbv : b ≠ v := fun h => hno_v a haK (h ▸ hab.symm)
                  have hbF := hF_closed a haF b hbv hab
                  have hbFw : b ∈ Fw := Finset.mem_erase.mpr ⟨hbw, hbF⟩
                  obtain ⟨_, har⟩ := (Finset.mem_filter.mp haK).2
                  exact Finset.mem_filter.mpr
                    ⟨hbFw, hbFw, har.trans (show HFw.Adj ⟨a, haFw⟩ ⟨b, hbFw⟩ from hab).reachable⟩
                · have hreach : ∀ a b : (K : Set V), (G.induce (K : Set V)).Reachable a b := by
                    have hreach_s : ∀ a : (K : Set V), (G.induce (K : Set V)).Reachable ⟨s, Finset.mem_filter.mpr ⟨hs, hs, Reachable.refl _⟩⟩ a := fun a => by
                      obtain ⟨haFw, har⟩ := (Finset.mem_filter.mp a.2).2
                      obtain ⟨r⟩ := har
                      have hlift : ∀ {u z : (Fw : Set V)} (p : HFw.Walk u z),
                          u ∈ (Fw.attach.filter fun x => HFw.Reachable ⟨s, hs⟩ x).map ⟨id, Function.injective_id⟩ →
                          True := fun _ _ => trivial
                      have hrec : ∀ {u z : (Fw : Set V)} (p : HFw.Walk u z),
                          (hu : HFw.Reachable ⟨s, hs⟩ u) →
                          (G.induce (K : Set V)).Reachable
                            ⟨u.1, Finset.mem_filter.mpr ⟨u.2, u.2, hu⟩⟩
                            ⟨z.1, Finset.mem_filter.mpr ⟨z.2, z.2, hu.trans p.reachable⟩⟩ := by
                        intro u z p
                        induction p with
                        | nil => intro _; exact Reachable.refl _
                        | @cons x y d hxy _ ihr =>
                          intro hx
                          have hy : HFw.Reachable ⟨s, hs⟩ y := hx.trans hxy.reachable
                          have hx' : (⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, hx⟩⟩ : (K : Set V)) =
                              ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, hx⟩⟩ := rfl
                          have hadjK : (G.induce (K : Set V)).Adj
                              ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, hx⟩⟩
                              ⟨y.1, Finset.mem_filter.mpr ⟨y.2, y.2, hy⟩⟩ := hxy
                          exact hadjK.reachable.trans (ihr hy)
                      exact hrec r (Reachable.refl _)
                    exact fun a b => (hreach_s a).symm.trans (hreach_s b)
                  exact { preconnected := hreach, nonempty := ⟨⟨s, Finset.mem_filter.mpr ⟨hs, hs, Reachable.refl _⟩⟩⟩ }
                · have hssub : K ⊂ F := by
                    rw [Finset.ssubset_iff_of_subset (hK_sub_Fw.trans (Finset.erase_subset _ _))]
                    exact ⟨w.1, hw_in_F, fun hwK => (Finset.mem_erase.mp (hK_sub_Fw hwK)).1 rfl⟩
                  exact Finset.card_lt_card hssub
              by_cases hFa : ∃ x ∈ Fa, G.Adj v x
              · have hno_v : ∀ y ∈ Fc, ¬ G.Adj v y := fun y hy hvy => hv_not_both ⟨hFa, y, hy, hvy⟩
                obtain ⟨hSC, hlt⟩ := hmk_cut c.1 hc_Fw hno_v
                change Fc.card < F.card at hlt
                have hle := hF_min Fc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.1, hSC⟩)
                omega
              · push Not at hFa
                obtain ⟨hSC, hlt⟩ := hmk_cut a₀.1 ha0_Fw hFa
                change Fa.card < F.card at hlt
                have hle := hF_min Fa (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.1, hSC⟩)
                omega
        -- Combine `hIH1`, `special_single_component_prop` on `G₂`, and `Lemma 2.2` (`indepDominationNumber_one_sum`)!
        obtain ⟨hEq2, hWitness2⟩ := special_single_component_prop hΔ G₂ hSp2 hX2_ne hX2_conn
        obtain ⟨S₂, hS2, hvS2, hS2_dom_rest⟩ := hWitness2 ⟨v, hv2⟩ hv_deg_G2
        have h1sum := indepDominationNumber_one_sum G V₁ V₂ v hv1 hv2 hinter huniv hnoedge S₂ hS2 hvS2
          fun x hx => by
            rcases hS2_dom_rest x (fun heq => hx (congrArg Subtype.val heq)) with xm | ⟨y, hy, hyn, hadj⟩
            · exact Or.inl xm
            · exact Or.inr ⟨y, hy, fun heq => hyn (Subtype.ext heq), hadj⟩
        have hV_sum : Fintype.card (V₁ : Set V) + Fintype.card (V₂ : Set V) - 1 = Fintype.card V := by
          change Fintype.card ↥V₁ + Fintype.card ↥V₂ - 1 = Fintype.card V
          rw [Fintype.card_coe V₁, Fintype.card_coe V₂]
          have h1 := Finset.card_union_add_card_inter V₁ V₂
          rw [hinter, huniv, Finset.card_univ, Finset.card_singleton] at h1
          omega
        have hD1_pos : 1 ≤ G₁.indepDominationNumber := by
          obtain ⟨S₁, -, hDom₁, hcard₁⟩ := exists_isNIndepDominatingSet_indepDominationNumber G₁
          rw [← hcard₁]
          rcases hDom₁ ⟨v, hv1⟩ with hm | ⟨w, hw, _⟩
          · exact Finset.card_pos.mpr ⟨⟨v, hv1⟩, hm⟩
          · exact Finset.card_pos.mpr ⟨w, hw⟩
        have hD2_pos : 1 ≤ G₂.indepDominationNumber := by
          rw [← hS2.card_eq]
          exact Finset.card_pos.mpr ⟨⟨v, hv2⟩, hvS2⟩
        have hV1_pos : 1 ≤ Fintype.card (V₁ : Set V) := by
          change 1 ≤ Fintype.card ↥V₁
          rw [Fintype.card_coe V₁]
          exact Finset.card_pos.mpr ⟨v, hv1⟩
        have hV2_pos : 1 ≤ Fintype.card (V₂ : Set V) := by
          change 1 ≤ Fintype.card ↥V₂
          rw [Fintype.card_coe V₂]
          exact Finset.card_pos.mpr ⟨v, hv2⟩
        have hc1 : Fintype.card (V₁ : Set V) = V₁.card := Fintype.card_coe V₁
        have hc2 : Fintype.card (V₂ : Set V) = V₂.card := Fintype.card_coe V₂
        change G.indepDominationNumber = G₁.indepDominationNumber + G₂.indepDominationNumber - 1 at h1sum
        rw [hc1] at hIH1 hV_sum hV1_pos
        rw [hc2] at hEq2 hV_sum hV2_pos
        rw [h1sum, ← hV_sum]
        have hD_ge : 1 ≤ G₁.indepDominationNumber + G₂.indepDominationNumber := by omega
        have hV_ge : 1 ≤ V₁.card + V₂.card := by omega
        zify [hD_ge, hV_ge] at hIH1 hEq2 ⊢
        have hstep : (↑Δ ^ 2 / 4 + ↑Δ : ℤ) * (↑G₁.indepDominationNumber + ↑G₂.indepDominationNumber - 1) =
            (↑Δ ^ 2 / 4 + ↑Δ) * ↑G₁.indepDominationNumber +
              (↑Δ ^ 2 / 4 + ↑Δ) * ↑G₂.indepDominationNumber - (↑Δ ^ 2 / 4 + ↑Δ) := by ring
        rw [hstep, hIH1, hEq2]
        ring

/-- **Proposition 3.1** (`arXiv:2202.09594`, `prop:special`):
Every `Δ`-special graph `G` (`Δ ≥ 4`) satisfies
`(Δ^2 / 4 + Δ) * i(G) = (Δ^2 / 4) * |V| + Δ`. -/
theorem prop_special {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (hΔ : 4 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hSp : IsDeltaSpecial Δ G) :
    (Δ ^ 2 / 4 + Δ) * G.indepDominationNumber = (Δ ^ 2 / 4) * Fintype.card V + Δ :=
  prop_special_aux (Fintype.card V) hΔ G (le_refl _) hSp

/-- Every non-trivial (`|V| ≥ 2`) `Δ`-special graph (`Δ ≥ 4`) has at least
`Δ^2 / 4 + Δ + 1` vertices. -/
theorem card_ge_of_nontrivial_special {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (hΔ : 4 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hSp : IsDeltaSpecial Δ G) (hNT : 2 ≤ Fintype.card V) :
    Δ ^ 2 / 4 + Δ + 1 ≤ Fintype.card V := by
  have hX_ne : (Finset.univ.filter (InCycle G)).Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have hnoC : ∀ v : V, ¬ InCycle G v := fun v hv => by
      have : v ∈ Finset.univ.filter (InCycle G) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [h0] at this; simp at this
    have := (special_of_no_cycles hSp hnoC).1
    omega
  obtain ⟨x₀, hx0⟩ := hX_ne
  let GX := G.induce ({v : V | InCycle G v} : Set V)
  let c₀ := GX.connectedComponentMk ⟨x₀, (Finset.mem_filter.mp hx0).2⟩
  let C : Finset V := Finset.univ.filter fun v =>
    ∃ hv : InCycle G v, GX.connectedComponentMk ⟨v, hv⟩ = c₀
  have hC_sub_X : ∀ a ∈ C, InCycle G a := fun a ha => (Finset.mem_filter.mp ha).2.1
  have hC_conn : (G.induce (C : Set V)).Connected := by
    have hreach : ∀ a b : (C : Set V), (G.induce (C : Set V)).Reachable a b := fun a b => by
      obtain ⟨haC, hac⟩ := (Finset.mem_filter.mp a.2).2
      obtain ⟨hbC, hbc⟩ := (Finset.mem_filter.mp b.2).2
      obtain ⟨q⟩ := ConnectedComponent.exact (hac.trans hbc.symm)
      have hlift : ∀ {s t : {v : V | InCycle G v}} (r : GX.Walk s t)
          (hs : GX.connectedComponentMk s = c₀) (ht : GX.connectedComponentMk t = c₀),
          (G.induce (C : Set V)).Reachable
            ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2, hs⟩⟩
            ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2, ht⟩⟩ := by
        intro s t r
        induction r with
        | nil => intro hs ht; rfl
        | @cons u w _ huw _ ihr =>
          intro hu hw
          have hwc : GX.connectedComponentMk w = c₀ :=
            (ConnectedComponent.connectedComponentMk_eq_of_adj huw).symm.trans hu
          exact (show (G.induce (C : Set V)).Adj
            ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hu⟩⟩
            ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, hwc⟩⟩ from huw).reachable.trans (ihr hwc hw)
      exact hlift q hac hbc
    exact { preconnected := hreach,
            nonempty := ⟨⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx0).2, rfl⟩⟩⟩ }
  -- Leaves attached to distinct vertices of `C` are pairwise disjoint (otherwise shared non-cycle neighbor `y` is in a cycle!)
  have hno_shared : ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₁ ≠ x₂ →
      ∀ y : V, ¬ InCycle G y → G.Adj x₁ y → G.Adj x₂ y → False := by
    intro x₁ hx1 x₂ hx2 hne y hyC hx1y hx2y
    obtain ⟨q⟩ := hC_conn.preconnected ⟨x₁, hx1⟩ ⟨x₂, hx2⟩
    have hy_not_C : y ∉ C := fun hyc => hyC (hC_sub_X y hyc)
    have hr : (G.induce ({z : V | z ≠ y} : Set V)).Reachable ⟨x₁, hx1y.ne⟩ ⟨x₂, hx2y.ne⟩ :=
      ⟨q.map ({ toFun := fun z => ⟨z.1, fun heq => hy_not_C (heq ▸ z.2)⟩, map_rel' := fun h => h } :
        G.induce (C : Set V) →g G.induce ({z : V | z ≠ y} : Set V))⟩
    exact hyC (inCycle_of_two_nbrs_reachable hx1y.symm hx2y.symm hne hr)
  -- Helper lower bound from degree `r` inside `C`: `C.card * (Δ - r + 1) ≤ Fintype.card V`
  have hcard_bound : ∀ r : ℕ, (∀ a ∈ C, ((G.neighborFinset a).filter (InCycle G)).card = r) →
      C.card * (Δ - r + 1) ≤ Fintype.card V := by
    intro r hreg
    let Y_C : Finset V := C.biUnion fun a => (G.neighborFinset a).filter fun y => ¬ InCycle G y
    have hdisj_CY : Disjoint C Y_C := by
      rw [Finset.disjoint_left]; intro a haC haY
      rw [Finset.mem_biUnion] at haY
      obtain ⟨_, _, ha_mem⟩ := haY
      exact (Finset.mem_filter.mp ha_mem).2 (hC_sub_X a haC)
    have hdisj_fibers : Set.PairwiseDisjoint (C : Set V)
        (fun a => (G.neighborFinset a).filter fun y => ¬ InCycle G y) := by
      intro a1 ha1 a2 ha2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro y hy1 hy2
      rw [Finset.mem_filter, mem_nb] at hy1 hy2
      exact hno_shared a1 ha1 a2 ha2 hne y hy1.2 hy1.1 hy2.1
    have hout_deg : ∀ a ∈ C, ((G.neighborFinset a).filter fun y => ¬ InCycle G y).card = Δ - r := by
      intro a haC
      have hdisj : Disjoint ((G.neighborFinset a).filter (InCycle G))
          ((G.neighborFinset a).filter fun y => ¬ InCycle G y) := by
        rw [Finset.disjoint_left]; intro y hy1 hy2
        exact (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy1).2
      have huniv : (G.neighborFinset a).filter (InCycle G) ∪
          (G.neighborFinset a).filter (fun y => ¬ InCycle G y) = G.neighborFinset a := by
        ext y; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hc := congrArg Finset.card huniv
      rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree,
        hSp.2.1 a (hC_sub_X a haC), hreg a haC] at hc
      omega
    have hYC_card : Y_C.card = C.card * (Δ - r) := by
      rw [Finset.card_biUnion hdisj_fibers,
        Finset.sum_congr rfl hout_deg, Finset.sum_const, smul_eq_mul]
    have hc_le := Finset.card_le_univ (C ∪ Y_C)
    rw [Finset.card_union_of_disjoint hdisj_CY, hYC_card] at hc_le
    nlinarith
  have hC_nbr_eq : ∀ (r : ℕ), C.card = r + 1 → (∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b) →
      ∀ a ∈ C, ((G.neighborFinset a).filter (InCycle G)).card = r := by
    intro r hC_card hcliq a haC
    have heq : (G.neighborFinset a).filter (InCycle G) = C.erase a := by
      ext b
      simp only [Finset.mem_filter, mem_nb, Finset.mem_erase]
      constructor
      · rintro ⟨hab, hbC⟩
        refine ⟨hab.ne', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbC, ?_⟩⟩
        have hadj_GX : GX.Adj ⟨a, hC_sub_X a haC⟩ ⟨b, hbC⟩ := hab
        exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj_GX).symm.trans (Finset.mem_filter.mp haC).2.2
      · rintro ⟨hba, hbC⟩
        exact ⟨hcliq a haC b hbC hba.symm, hC_sub_X b hbC⟩
    rw [heq, Finset.card_erase_of_mem haC, hC_card]
    omega
  rcases hSp.2.2.2 c₀ with ⟨hcard, hcliq⟩ | ⟨hcard, hcliq⟩ | ⟨rfl, _, h3, hreg⟩
  · have hbound := hcard_bound ((Δ + 1) / 2) (hC_nbr_eq ((Δ + 1) / 2) hcard hcliq)
    rw [show (Finset.univ.filter fun v => ∃ hv : InCycle G v, GX.connectedComponentMk ⟨v, hv⟩ = c₀) = C from rfl] at hcard
    rw [hcard] at hbound
    have hdiv : ((Δ + 1) / 2 + 1) * (Δ - (Δ + 1) / 2 + 1) = Δ ^ 2 / 4 + Δ + 1 := by
      rcases Nat.even_or_odd Δ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have he1 : (k + k + 1) / 2 = k := by omega
        have he2 : (k + k) ^ 2 / 4 = k * k := by
          rw [show (k + k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_right _ (by omega)]
        have he3 : k + k - k = k := by omega
        rw [he1, he2, he3]; ring
      · have ho1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
        have ho2 : (2 * k + 1) ^ 2 / 4 = k * k + k := by
          rw [show (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 by ring]
          omega
        have ho3 : 2 * k + 1 - (k + 1) = k := by omega
        rw [ho1, ho2, ho3]; ring
    omega
  · have hbound := hcard_bound (Δ / 2) (hC_nbr_eq (Δ / 2) hcard hcliq)
    rw [show (Finset.univ.filter fun v => ∃ hv : InCycle G v, GX.connectedComponentMk ⟨v, hv⟩ = c₀) = C from rfl] at hcard
    rw [hcard] at hbound
    have hdiv : (Δ / 2 + 1) * (Δ - Δ / 2 + 1) = Δ ^ 2 / 4 + Δ + 1 := by
      rcases Nat.even_or_odd Δ with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have he1 : (k + k) / 2 = k := by omega
        have he2 : (k + k) ^ 2 / 4 = k * k := by
          rw [show (k + k) ^ 2 = 4 * (k * k) by ring, Nat.mul_div_right _ (by omega)]
        have he3 : k + k - k = k := by omega
        rw [he1, he2, he3]; ring
      · have ho1 : (2 * k + 1) / 2 = k := by omega
        have ho2 : (2 * k + 1) ^ 2 / 4 = k * k + k := by
          rw [show (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 by ring]
          omega
        have ho3 : 2 * k + 1 - k = k + 1 := by omega
        rw [ho1, ho2, ho3]; ring
    omega
  · have hbound := hcard_bound 2 hreg
    rw [show (Finset.univ.filter fun v => ∃ hv : InCycle G v, GX.connectedComponentMk ⟨v, hv⟩ = c₀) = C from rfl] at h3
    norm_num at hbound ⊢
    omega

end PropSpecial

end IndepDomination




