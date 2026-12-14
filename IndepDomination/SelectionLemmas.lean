module

/-
Copyright (c) 2026 Krishna Pusuluri and AI Assistants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import IndepDomination.SpecialGraphs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

@[expose] public section

/-!
# Selection Lemmas and Star-Block Gluing (Cho–Kim–Kim–Oum, Sections 2 & 4)

Formalizes:
- `deg1Count` (number of degree-1 neighbors of a vertex) and `isoCount` (`n_0(G)`),
- Isolated-vertex characterization and exact sum formula for `G - N[v]`,
- `lemma_all_d1` (`lem:all-d1` for all `k = Δ - d₁ ≥ 1`),
- `lemma_select` (`lem:select`),
- `lemma_ineq` (`lem:ineq`) and `lemma_select2` (`lem:select2`), and
- `isDeltaSpecial_of_star_blocks`: gluing `Δ`-special blocks meeting only at a non-cycle
  cut vertex preserves `IsDeltaSpecial Δ`.
-/

open SimpleGraph Finset

namespace IndepDomination

section Degree1AndIso

/-- Number of degree-`1` neighbors of vertex `v` in `G`. -/
def deg1Count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ((G.neighborFinset v).filter fun u => G.degree u = 1).card

/-- Number of isolated vertices (`G.degree v = 0`) in `G`. -/
def isoCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v : V => G.degree v = 0).card

/-- Any vertex `y` having two distinct neighbors `u ≠ w` satisfies `2 ≤ G.degree y`. -/
lemma two_le_degree_of_adj_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {y u w : V}
    (hyu : G.Adj y u) (hyw : G.Adj y w) (huw : u ≠ w) : 2 ≤ G.degree y := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzu | hzw
    · rw [hzu]; exact (SimpleGraph.mem_neighborFinset G y u).mpr hyu
    · rw [hzw]; exact (SimpleGraph.mem_neighborFinset G y w).mpr hyw
  calc 2 = ({u, w} : Finset V).card := (Finset.card_pair huw).symm
    _ ≤ (G.neighborFinset y).card := Finset.card_le_card hsub

/-- If `y` has `G.degree y = 1` and `G.Adj y u`, then `u` is the unique neighbor of `y`. -/
lemma eq_of_degree_eq_one_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {y u w : V}
    (hdeg : G.degree y = 1) (hyu : G.Adj y u) (hyw : G.Adj y w) : u = w := by
  by_contra hne
  have h2 := two_le_degree_of_adj_ne hyu hyw hne
  omega

/-- Any path between two vertices of degree `≥ 2` uses only vertices of degree `≥ 2`.
Hence in a connected graph, the induced subgraph on `{w | 2 ≤ G.degree w}` is connected
whenever that set is nonempty. -/
lemma connected_induce_deg_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (hex2 : ∃ w₀ : V, 2 ≤ G.degree w₀) :
    (G.induce ({w : V | 2 ≤ G.degree w} : Set V)).Connected := by
  classical
  let Y : Set V := {w : V | 2 ≤ G.degree w}
  obtain ⟨w₀, hw0⟩ := hex2
  have hreach : ∀ a b : Y, (G.induce Y).Reachable a b := fun a b => by
    obtain ⟨p, hp, _⟩ := hConn.exists_path_of_dist a.1 b.1
    have hmem : ∀ {s t : V} (q : G.Walk s t), q.IsPath → s ∈ Y → t ∈ Y →
        ∀ u ∈ q.support, u ∈ Y := by
      intro s t q hqp hs ht u hu
      induction q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hu
        subst hu; exact hs
      | @cons x y z hxy q' ih =>
        have hqp' := hqp.of_cons
        rw [Walk.support_cons, List.mem_cons] at hu
        rcases hu with rfl | hu'
        · exact hs
        · cases q' with
          | nil =>
            simp only [Walk.support_nil, List.mem_singleton] at hu'
            subst hu'; exact ht
          | @cons _ z' _ hyz' q'' =>
            have hy_in_Y : y ∈ Y := by
              have hnd := hqp.support_nodup
              simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
              have hxz : x ≠ z' := fun h => hnd.1 (Or.inr (h ▸ Walk.start_mem_support q''))
              exact two_le_degree_of_adj_ne hxy.symm hyz' hxz
            exact ih hqp' hy_in_Y ht hu'
    have liftY : ∀ {s t : V} (q : G.Walk s t) (hsupp : ∀ u ∈ q.support, u ∈ Y),
        (G.induce Y).Reachable ⟨s, hsupp s (Walk.start_mem_support _)⟩
          ⟨t, hsupp t (Walk.end_mem_support _)⟩ := by
      intro s t q hsupp
      induction q with
      | nil => exact Reachable.refl _
      | @cons x y z hxy q' ih =>
        have hstep : (G.induce Y).Adj ⟨x, hsupp x (Walk.start_mem_support _)⟩
            ⟨y, hsupp y (List.mem_cons_of_mem _ (Walk.start_mem_support _))⟩ := hxy
        exact hstep.reachable.trans (ih fun u hu => hsupp u (List.mem_cons_of_mem _ hu))
    exact liftY p (hmem p hp a.2 b.2)
  exact { preconnected := hreach, nonempty := ⟨⟨w₀, hw0⟩⟩ }

/-- Every isolated vertex `z` of `G - N[v]` (when `G` is connected and every vertex of
degree `≥ 2` has at least one degree-`1` neighbor) has `G.degree z = 1` and its unique
`G`-neighbor `y` satisfies `G.Adj v y` and `2 ≤ G.degree y`. -/
lemma isolated_complClosedNbr_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (v : V) (hHasDeg1 : ∀ u : V, 2 ≤ G.degree u → 1 ≤ deg1Count G u) :
    let R : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
    ∀ z : R, (G.induce R).degree z = 0 →
      G.degree z.1 = 1 ∧ ∃ y : V, G.Adj z.1 y ∧ G.Adj v y ∧ 2 ≤ G.degree y := by
  intro R z hz0
  have hno_R : ∀ w : V, w ∈ R → ¬ G.Adj z.1 w := by
    intro w hw hzw
    have hadj : (G.induce R).Adj z ⟨w, hw⟩ := hzw
    have hpos : 0 < ((G.induce R).neighborFinset z).card :=
      Finset.card_pos.mpr ⟨⟨w, hw⟩, (SimpleGraph.mem_neighborFinset (G.induce R) z _).mpr hadj⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, hz0] at hpos
    omega
  have hz_ne_v : z.1 ≠ v := z.2.1
  have hz_nadj_v : ¬ G.Adj v z.1 := z.2.2
  have hnbr_in_Nv : ∀ w : V, G.Adj z.1 w → G.Adj v w := fun w hzw => by
    by_contra hnv
    by_cases hwv : w = v
    · exact hz_nadj_v (hwv ▸ hzw.symm)
    · exact hno_R w ⟨hwv, hnv⟩ hzw
  have hdeg_pos : 1 ≤ G.degree z.1 := by
    obtain ⟨p⟩ := hConn.preconnected z.1 v
    have hex_adj : ∀ {a b : V} (r : G.Walk a b), a ≠ b → ∃ w, G.Adj a w := by
      intro a b r hne
      cases r with
      | nil => exact (hne rfl).elim
      | cons hadj _ => exact ⟨_, hadj⟩
    obtain ⟨w, hadj⟩ := hex_adj p hz_ne_v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G z.1 w).mpr hadj⟩
  have hdeg_lt2 : G.degree z.1 < 2 := by
    by_contra hge2
    push Not at hge2
    have h1 := hHasDeg1 z.1 hge2
    obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
    have huv_adj : G.Adj v u := hnbr_in_Nv u hu.1
    have h2 : 2 ≤ G.degree u := two_le_degree_of_adj_ne hu.1.symm huv_adj.symm hz_ne_v
    omega
  have hdeg1 : G.degree z.1 = 1 := by omega
  have hdeg1' := hdeg1
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg1
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset z.1).card)
  rw [SimpleGraph.mem_neighborFinset] at hy
  have hvy := hnbr_in_Nv y hy
  exact ⟨hdeg1', y, hy, hvy, two_le_degree_of_adj_ne hy.symm hvy.symm hz_ne_v⟩

/-- Upper bound `isoCount (G - N[v])` by summing `deg1Count G y` over `y ∈ N_G(v)`
with `2 ≤ G.degree y`. -/
lemma isoCount_complClosedNbr_le_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (v : V) (hHasDeg1 : ∀ u : V, 2 ≤ G.degree u → 1 ≤ deg1Count G u) :
    isoCount (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) ≤
      ∑ y ∈ (G.neighborFinset v).filter (fun u => 2 ≤ G.degree u), deg1Count G y := by
  classical
  let R : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
  let H := G.induce R
  let S_ge2 := (G.neighborFinset v).filter fun u => 2 ≤ G.degree u
  let target : Finset V := S_ge2.biUnion fun y => (G.neighborFinset y).filter fun z => G.degree z = 1
  let isoV : Finset V := (Finset.univ.filter fun z : R => H.degree z = 0).image Subtype.val
  have hcard_iso : isoCount H = isoV.card := by
    rw [isoCount, Finset.card_image_of_injective _ Subtype.val_injective]
  have hsub : isoV ⊆ target := fun z hz => by
    obtain ⟨⟨z, hzR⟩, hzmem, rfl⟩ := Finset.mem_image.mp hz
    have hz0 : H.degree ⟨z, hzR⟩ = 0 := (Finset.mem_filter.mp hzmem).2
    obtain ⟨hz1, y, hzy, hvy, hy2⟩ := isolated_complClosedNbr_spec G hConn v hHasDeg1 ⟨z, hzR⟩ hz0
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr
      ⟨(SimpleGraph.mem_neighborFinset G v y).mpr hvy, hy2⟩,
      Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G y z).mpr hzy.symm, hz1⟩⟩
  have htarget_card : target.card ≤ ∑ y ∈ S_ge2, deg1Count G y := Finset.card_biUnion_le
  rw [hcard_iso]
  exact (Finset.card_le_card hsub).trans htarget_card

/-- Exact count of `isoCount (G - N[v])` when `2 ≤ G.degree v` and every vertex of
degree `≥ 2` has at least one degree-`1` neighbor. -/
lemma isoCount_complClosedNbr_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hConn : G.Connected)
    (v : V) (hv2 : 2 ≤ G.degree v)
    (hHasDeg1 : ∀ u : V, 2 ≤ G.degree u → 1 ≤ deg1Count G u) :
    isoCount (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) =
      ∑ y ∈ (G.neighborFinset v).filter (fun u => 2 ≤ G.degree u), deg1Count G y := by
  classical
  let R : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
  let H := G.induce R
  let S_ge2 := (G.neighborFinset v).filter fun u => 2 ≤ G.degree u
  let target : Finset V := S_ge2.biUnion fun y => (G.neighborFinset y).filter fun z => G.degree z = 1
  let isoV : Finset V := (Finset.univ.filter fun z : R => H.degree z = 0).image Subtype.val
  have hcard_iso : isoCount H = isoV.card := by
    rw [isoCount, Finset.card_image_of_injective _ Subtype.val_injective]
  have heq : isoV = target := by
    ext z
    constructor
    · intro hz
      obtain ⟨⟨z, hzR⟩, hzmem, rfl⟩ := Finset.mem_image.mp hz
      have hz0 : H.degree ⟨z, hzR⟩ = 0 := (Finset.mem_filter.mp hzmem).2
      obtain ⟨hz1, y, hzy, hvy, hy2⟩ := isolated_complClosedNbr_spec G hConn v hHasDeg1 ⟨z, hzR⟩ hz0
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G v y).mpr hvy, hy2⟩,
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G y z).mpr hzy.symm, hz1⟩⟩
    · intro hz
      obtain ⟨y, hy, hz1⟩ := Finset.mem_biUnion.mp hz
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy hz1
      have hz_ne_v : z ≠ v := fun h => by rw [h] at hz1; omega
      have hvy := hy.1
      have hyz := hz1.1
      have hdegz := hz1.2
      have hznadj_v : ¬ G.Adj v z := fun hvz => by
        have hy_eq_v := eq_of_degree_eq_one_adj hdegz hyz.symm hvz.symm
        exact G.ne_of_adj hvy hy_eq_v.symm
      have hzR : z ∈ R := ⟨hz_ne_v, hznadj_v⟩
      have hz0 : H.degree ⟨z, hzR⟩ = 0 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        have hw_eq_y : w.1 = y := eq_of_degree_eq_one_adj hdegz hw hyz.symm
        exact w.2.2 (hw_eq_y ▸ hvy)
      exact Finset.mem_image.mpr ⟨⟨z, hzR⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0⟩, rfl⟩
  have hdisj : Set.PairwiseDisjoint (S_ge2 : Set V)
      (fun y => (G.neighborFinset y).filter fun z => G.degree z = 1) := by
    intro y₁ hy₁ y₂ hy₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz₁ hz₂
    exact hne (eq_of_degree_eq_one_adj hz₁.2 hz₁.1.symm hz₂.1.symm)
  rw [hcard_iso, heq, Finset.card_biUnion hdisj]
  rfl

/-- Partition `(G.neighborFinset v)` into degree-`1` neighbors and degree-`≥ 2` neighbors
when `G` is connected and `2 ≤ G.degree v`. -/
lemma card_nbr_ge2_eq_degree_sub_deg1Count {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (_hConn : G.Connected)
    (v : V) (_hv2 : 2 ≤ G.degree v) :
    ((G.neighborFinset v).filter fun u => 2 ≤ G.degree u).card + deg1Count G v = G.degree v := by
  let A := (G.neighborFinset v).filter fun u => 2 ≤ G.degree u
  let B := (G.neighborFinset v).filter fun u => G.degree u = 1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro u ha hb
    rw [Finset.mem_filter] at ha hb; omega
  have huniv : A ∪ B = G.neighborFinset v := by
    ext u
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hu
      have hpos : 1 ≤ G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr
          ((SimpleGraph.mem_neighborFinset G v u).mp hu).symm⟩
      rcases Nat.lt_or_ge (G.degree u) 2 with hlt | hge
      · exact Or.inr ⟨hu, by omega⟩
      · exact Or.inl ⟨hu, hge⟩
  rw [deg1Count, ← Finset.card_union_of_disjoint hdisj, huniv,
    SimpleGraph.card_neighborFinset_eq_degree]

end Degree1AndIso

section LemmaAllD1

/-- Any connected finite graph `H` with `∀ x, H.degree x ≤ 1` has at most `2` vertices. -/
lemma card_le_two_of_connected_deg_le_one {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hConn : H.Connected) (hdeg1 : ∀ x : W, H.degree x ≤ 1) :
    Fintype.card W ≤ 2 := by
  obtain ⟨u⟩ := hConn.nonempty
  by_cases h0 : H.degree u = 0
  · have hall : ∀ w : W, w = u := fun w => by
      obtain ⟨p⟩ := hConn.preconnected w u
      have hwalk : ∀ {a : W} (r : H.Walk a u), a = u := by
        intro a r
        cases r.reverse with
        | nil => rfl
        | @cons _ x _ hux _ =>
          exfalso
          have hpos : 0 < (H.neighborFinset u).card :=
            Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset H u x).mpr hux⟩
          rw [SimpleGraph.card_neighborFinset_eq_degree, h0] at hpos
          omega
      exact hwalk p
    rw [Fintype.card_eq_one_iff.mpr ⟨u, hall⟩]
    omega
  · have hu1 : H.degree u = 1 := by have := hdeg1 u; omega
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hu1
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset u).card)
    rw [SimpleGraph.mem_neighborFinset] at hv
    have hu1' : H.degree u = 1 := by rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact hu1
    have hv1 : H.degree v = 1 := by
      have hle := hdeg1 v
      have hpos : 1 ≤ H.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset H v u).mpr hv.symm⟩
      omega
    have hall : ∀ w : W, w = u ∨ w = v := fun w => by
      obtain ⟨p, hp, _⟩ := hConn.exists_path_of_dist u w
      cases p with
      | nil => exact Or.inl rfl
      | @cons _ b _ hub p1 =>
        have hbu : b = v := eq_of_degree_eq_one_adj hu1' hub hv
        subst hbu
        cases p1 with
        | nil => exact Or.inr rfl
        | @cons _ c _ hvc _ =>
          exfalso
          have hcu : c = u := eq_of_degree_eq_one_adj hv1 hvc hv.symm
          subst hcu
          have hnd := hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          exact hnd.1 (Or.inr (Walk.start_mem_support _))
    have hsub : (Finset.univ : Finset W) ⊆ {u, v} := fun w _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hall w
    calc Fintype.card W = (Finset.univ : Finset W).card := (Finset.card_univ).symm
      _ ≤ ({u, v} : Finset W).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

/-- A connected graph with maximum degree `≤ 2` that is not an odd `2`-regular cycle
is `2`-colorable. -/
lemma two_colorable_of_connected_deg_le_two_not_odd_cycle {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hConn : H.Connected) (hdeg2 : ∀ w : W, H.degree w ≤ 2)
    (hnot_odd : ¬ (Odd (Fintype.card W) ∧ ∀ w : W, H.degree w = 2)) :
    H.Colorable 2 := by
  classical
  by_cases hreg : ∀ w : W, H.degree w = 2
  · have heven : Fintype.card W % 2 = 0 := by
      have hno : ¬ Odd (Fintype.card W) := fun h => hnot_odd ⟨h, hreg⟩
      rw [Nat.odd_iff] at hno
      omega
    obtain ⟨u₀⟩ := hConn.nonempty
    have hu0_pos : 0 < (H.neighborFinset u₀).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u₀]; omega
    obtain ⟨v₀, hv0⟩ := Finset.card_pos.mp hu0_pos
    rw [SimpleGraph.mem_neighborFinset] at hv0
    have huv_ne : u₀ ≠ v₀ := H.ne_of_adj hv0
    let H' := H.deleteEdges ({s(u₀, v₀)} : Set (Sym2 W))
    have hH'_deg_u : H'.degree u₀ = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : H'.neighborFinset u₀ = (H.neighborFinset u₀).erase v₀ := by
        ext x
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
          SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨hux, hne⟩
          exact ⟨fun h => hne (Or.inl ⟨rfl, h⟩), hux⟩
        · rintro ⟨hxu, hux⟩
          refine ⟨hux, fun h => ?_⟩
          rcases h with ⟨-, hxv⟩ | ⟨huv, -⟩
          · exact hxu hxv
          · exact huv_ne huv
      rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H u₀ v₀).mpr hv0),
        SimpleGraph.card_neighborFinset_eq_degree, hreg u₀]
    have hH'_deg_v : H'.degree v₀ = 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : H'.neighborFinset v₀ = (H.neighborFinset v₀).erase u₀ := by
        ext x
        rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
          SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨hvx, hne⟩
          exact ⟨fun h => hne (Or.inr ⟨rfl, h⟩), hvx⟩
        · rintro ⟨hxu, hvx⟩
          refine ⟨hvx, fun h => ?_⟩
          rcases h with ⟨hvu, -⟩ | ⟨-, hxu'⟩
          · exact huv_ne hvu.symm
          · exact hxu hxu'
      rw [heq, Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset H v₀ u₀).mpr hv0.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hreg v₀]
    have hH'_deg_other : ∀ x : W, x ≠ u₀ → x ≠ v₀ → H'.degree x = 2 := fun x hxu hxv => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have heq : H'.neighborFinset x = H.neighborFinset x := by
        ext y
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
          SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
        refine ⟨And.left, fun hxy => ⟨hxy, fun h => ?_⟩⟩
        rcases h with ⟨h1, -⟩ | ⟨h2, -⟩
        · exact hxu h1
        · exact hxv h2
      rw [heq, SimpleGraph.card_neighborFinset_eq_degree, hreg x]
    have hH'_deg_le2 : ∀ x : W, H'.degree x ≤ 2 := fun x => by
      by_cases h1 : x = u₀
      · subst h1; omega
      · by_cases h2 : x = v₀
        · subst h2; omega
        · rw [hH'_deg_other x h1 h2]
    have hH'_conn : H'.Connected := by
      let K : Finset W := Finset.univ.filter fun w => H'.Reachable u₀ w
      have hu0_K : u₀ ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
      have hK_closed : ∀ a ∈ (K : Set W), ∀ b : W, H'.Adj a b → b ∈ (K : Set W) := by
        intro a ha b hab
        rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_univ _, ha.2.trans hab.reachable⟩
      have hv0_K : v₀ ∈ K := by
        by_contra hv0_nK
        let HK := H'.induce (K : Set W)
        have hsum := HK.sum_degrees_eq_twice_card_edges
        have hodd_sum : Odd (∑ x : (K : Set W), HK.degree x) := by
          have huK : (⟨u₀, hu0_K⟩ : (K : Set W)) ∈ Finset.univ := Finset.mem_univ _
          have hdeg_HK : ∀ x : (K : Set W), HK.degree x = H'.degree x.1 := fun x =>
            degree_induce_of_isolated_closed H' K hK_closed x
          have hval : ∑ x : (K : Set W), HK.degree x =
              ∑ x : (K : Set W), (if x.1 = u₀ then 1 else 2) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [hdeg_HK x]
            by_cases hxu : x.1 = u₀
            · rw [if_pos hxu, hxu, hH'_deg_u]
            · have hxv : x.1 ≠ v₀ := fun h => hv0_nK (h ▸ x.2)
              rw [if_neg hxu, hH'_deg_other x.1 hxu hxv]
          rw [hval, ← Finset.add_sum_erase Finset.univ _ huK]
          have hrest : ∀ x ∈ (Finset.univ : Finset (K : Set W)).erase ⟨u₀, hu0_K⟩,
              (if x.1 = u₀ then 1 else 2) = 2 := fun x hx => by
            rw [if_neg fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)]
          rw [Finset.sum_congr rfl hrest, Finset.sum_const, Finset.card_erase_of_mem huK,
            Finset.card_univ, smul_eq_mul, if_pos rfl]
          have hposK : 1 ≤ Fintype.card (K : Set W) := Fintype.card_pos_iff.mpr ⟨⟨u₀, hu0_K⟩⟩
          rw [Nat.odd_iff]; omega
        rw [hsum, two_mul] at hodd_sum
        exact (Nat.not_odd_iff_even.mpr ⟨HK.edgeFinset.card, rfl⟩) hodd_sum
      have hall_K : ∀ w : W, w ∈ K := fun w => by
        obtain ⟨p⟩ := hConn.preconnected u₀ w
        have hwalk : ∀ {s t : W} (q : H.Walk s t), s ∈ K → t ∈ K := by
          intro s t q hs
          induction q with
          | nil => exact hs
          | @cons a b c hab _ ih =>
            apply ih
            by_cases heq : s(a, b) = s(u₀, v₀)
            · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hv0_K
              · exact hu0_K
            · exact hK_closed a hs b (SimpleGraph.deleteEdges_adj.mpr
                ⟨hab, fun h => heq (Set.mem_singleton_iff.mp h)⟩)
        exact hwalk p hu0_K
      exact { preconnected := fun a b => (Finset.mem_filter.mp (hall_K a)).2.symm.trans
                (Finset.mem_filter.mp (hall_K b)).2,
              nonempty := ⟨u₀⟩ }
    obtain ⟨col⟩ := colorable_of_connected_deg_lt H' (by omega : 0 < 2) hH'_conn hH'_deg_le2
      u₀ (by omega)
    have hcol_ne : col u₀ ≠ col v₀ := by
      intro hsame
      let c₀ := col u₀
      let A₀ : Finset W := Finset.univ.filter fun w => col w = c₀
      let A₁ : Finset W := Finset.univ.filter fun w => col w ≠ c₀
      have hu0_A0 : u₀ ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hv0_A0 : v₀ ∈ A₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsame.symm⟩
      have hsum := sum_card_nbr_inter_eq H' A₀ A₁
      have hL : ∑ a ∈ A₀, (H'.neighborFinset a ∩ A₁).card = 2 * A₀.card - 2 := by
        have hi : ∀ a ∈ A₀, (H'.neighborFinset a ∩ A₁).card = H'.degree a := fun a ha => by
          have hsub : H'.neighborFinset a ⊆ A₁ := fun b hb => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbc => ?_⟩
            have hne := col.valid ((SimpleGraph.mem_neighborFinset H' a b).mp hb)
            exact hne ((Finset.mem_filter.mp ha).2.trans hbc.symm)
          rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree]
        rw [Finset.sum_congr rfl hi, ← Finset.add_sum_erase A₀ _ hu0_A0]
        have hv0_er : v₀ ∈ A₀.erase u₀ := Finset.mem_erase.mpr ⟨huv_ne.symm, hv0_A0⟩
        rw [← Finset.add_sum_erase (A₀.erase u₀) _ hv0_er]
        have hrest : ∀ a ∈ (A₀.erase u₀).erase v₀, H'.degree a = 2 := fun a ha =>
          hH'_deg_other a (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
            (Finset.mem_erase.mp ha).1
        rw [Finset.sum_congr rfl hrest, Finset.sum_const,
          Finset.card_erase_of_mem hv0_er, Finset.card_erase_of_mem hu0_A0,
          hH'_deg_u, hH'_deg_v, smul_eq_mul]
        have hc2 : 2 ≤ A₀.card := by
          have hsub : ({u₀, v₀} : Finset W) ⊆ A₀ := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hu0_A0
            · rw [Finset.mem_singleton] at hz; subst hz; exact hv0_A0
          calc 2 = ({u₀, v₀} : Finset W).card := (Finset.card_pair huv_ne).symm
            _ ≤ A₀.card := Finset.card_le_card hsub
        omega
      have hR : ∑ b ∈ A₁, (H'.neighborFinset b ∩ A₀).card = 2 * A₁.card := by
        have hi : ∀ b ∈ A₁, (H'.neighborFinset b ∩ A₀).card = 2 := fun b hb => by
          have hsub : H'.neighborFinset b ⊆ A₀ := fun a ha => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hne := col.valid ((SimpleGraph.mem_neighborFinset H' b a).mp ha)
            have h2a := (col a).isLt
            have h2b := (col b).isLt
            have h2c := c₀.isLt
            have hb1 : (col b).val ≠ c₀.val := fun h => (Finset.mem_filter.mp hb).2 (Fin.ext h)
            have hba : (col b).val ≠ (col a).val := fun h => hne (Fin.ext h)
            exact Fin.ext (by omega)
          have hbu : b ≠ u₀ := fun h => (Finset.mem_filter.mp hb).2 (h ▸ rfl)
          have hbv : b ≠ v₀ := fun h => (Finset.mem_filter.mp hb).2 (h ▸ hsame.symm)
          rw [Finset.inter_eq_left.mpr hsub, SimpleGraph.card_neighborFinset_eq_degree,
            hH'_deg_other b hbu hbv]
        rw [Finset.sum_congr rfl hi, Finset.sum_const, smul_eq_mul, mul_comm]
      have hcard_sum : A₀.card + A₁.card = Fintype.card W := by
        have hdisj : Disjoint A₀ A₁ := by
          rw [Finset.disjoint_left]; intro w h0 h1
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
        have huniv : A₀ ∪ A₁ = Finset.univ := by
          ext w; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact eq_or_ne (col w) c₀
        rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
      have hc2 : 2 ≤ A₀.card := by
        have hsub : ({u₀, v₀} : Finset W) ⊆ A₀ := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hu0_A0
          · rw [Finset.mem_singleton] at hz; subst hz; exact hv0_A0
        calc 2 = ({u₀, v₀} : Finset W).card := (Finset.card_pair huv_ne).symm
          _ ≤ A₀.card := Finset.card_le_card hsub
      omega
    refine ⟨SimpleGraph.Coloring.mk col fun {a b} hab => ?_⟩
    by_cases hmatch : s(a, b) = s(u₀, v₀)
    · rcases Sym2.eq_iff.mp hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcol_ne
      · exact hcol_ne.symm
    · exact col.valid (SimpleGraph.deleteEdges_adj.mpr
        ⟨hab, fun h => hmatch (Set.mem_singleton_iff.mp h)⟩)
  · push Not at hreg
    obtain ⟨w₀, hw0⟩ := hreg
    exact colorable_of_connected_deg_lt H (by omega : 0 < 2) hConn hdeg2 w₀
      (by have := hdeg2 w₀; omega)

/-- From a `2`-coloring of `W`, extract an independent set covering at least half of `W`. -/
lemma exists_indepSet_two_mul_ge_card_of_twoColorable {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hCol : H.Colorable 2) :
    ∃ S : Finset W, H.IsIndepSet (S : Set W) ∧ Fintype.card W ≤ 2 * S.card := by
  classical
  obtain ⟨col⟩ := hCol
  let S₀ : Finset W := Finset.univ.filter fun w => col w = 0
  let S₁ : Finset W := Finset.univ.filter fun w => col w = 1
  have hsum : S₀.card + S₁.card = Fintype.card W := by
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]; intro w h0 h1
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      exact absurd (e0.symm.trans e1) (by decide)
    have huniv : S₀ ∪ S₁ = Finset.univ := by
      ext w
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h2 := (col w).isLt
      by_cases h0 : (col w).val = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by omega))
    rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
  have hind : ∀ c : Fin 2, H.IsIndepSet ((Finset.univ.filter fun w => col w = c : Finset W) : Set W) :=
    fun c => by
      rw [H.isIndepSet_iff]
      intro a ha b hb _ hadj
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact col.valid hadj (ha.2.trans hb.2.symm)
  by_cases h01 : S₀.card ≥ S₁.card
  · exact ⟨S₀, hind 0, by omega⟩
  · exact ⟨S₁, hind 1, by omega⟩

/-- **Lemma 2.3** (`arXiv:2202.09594`, `lem:all-d1`):
Let `4 ≤ Δ`, `1 ≤ d₁ < Δ`, and let `G` be a connected graph with max degree `≤ Δ`,
at least one vertex of degree `≥ 2`, where every vertex of degree `≥ 2` has exactly `d₁`
degree-`1` neighbors. Unless `G - X` (induced on vertices of degree `≥ 2`) is complete
on `Δ - d₁ + 1` vertices or (when `Δ - d₁ = 2`) an odd `2`-regular cycle,
`((d₁ + 1) * (Δ - d₁)) * i(G) ≤ ((d₁ + 1) * (Δ - d₁) - (Δ - 1)) * |V|`. -/
theorem lemma_all_d1 {V : Type*} [Fintype V] [DecidableEq V]
    {Δ d₁ : ℕ} (_hΔ : 4 ≤ Δ) (hd1_pos : 1 ≤ d₁) (hd1_lt : d₁ < Δ)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ v : V, G.degree v ≤ Δ)
    (hex2 : ∃ v : V, 2 ≤ G.degree v)
    (hExact : ∀ v : V, 2 ≤ G.degree v → deg1Count G v = d₁)
    (hNotK : ¬ (Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) = Δ - d₁ + 1 ∧
      ∀ a b : ({w : V | 2 ≤ G.degree w} : Set V), a ≠ b →
        (G.induce ({w : V | 2 ≤ G.degree w} : Set V)).Adj a b))
    (hNotOddC : ¬ (Δ - d₁ = 2 ∧ Odd (Fintype.card ({w : V | 2 ≤ G.degree w} : Set V)) ∧
      ∀ a : ({w : V | 2 ≤ G.degree w} : Set V),
        (G.induce ({w : V | 2 ≤ G.degree w} : Set V)).degree a = 2)) :
    (d₁ + 1) * (Δ - d₁) * G.indepDominationNumber ≤
      ((d₁ + 1) * (Δ - d₁) - (Δ - 1)) * Fintype.card V := by
  classical
  let Y : Finset V := Finset.univ.filter fun w => 2 ≤ G.degree w
  let H := G.induce (Y : Set V)
  let k := Δ - d₁
  have hk_pos : 1 ≤ k := by omega
  have hY_ne : Y.Nonempty := by
    obtain ⟨v₀, hv0⟩ := hex2
    exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩
  have hH_conn : H.Connected := by
    have hc := connected_induce_deg_ge_two G hConn hex2
    have hreach : ∀ a b : (Y : Set V), H.Reachable a b := fun a b => by
      obtain ⟨q⟩ := hc.preconnected ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
        ⟨b.1, (Finset.mem_filter.mp b.2).2⟩
      let phi : (G.induce ({w : V | 2 ≤ G.degree w} : Set V)) →g H :=
        { toFun := fun z => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
          map_rel' := fun h => h }
      exact ⟨q.map phi⟩
    obtain ⟨v₀, hv0⟩ := hex2
    exact { preconnected := hreach,
            nonempty := ⟨⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩⟩ }
  have hH_deg : ∀ y : (Y : Set V), H.degree y ≤ k := fun y => by
    have hy2 : 2 ≤ G.degree y.1 := (Finset.mem_filter.mp y.2).2
    have himg : (H.neighborFinset y).image Subtype.val ⊆
        (G.neighborFinset y.1).filter fun u => G.degree u ≠ 1 := by
      intro z hz
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
      rw [SimpleGraph.mem_neighborFinset] at hz'
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      have hz2 : 2 ≤ G.degree z'.1 := (Finset.mem_filter.mp z'.2).2
      exact ⟨hz', by omega⟩
    have hc := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    have hdisj : Disjoint ((G.neighborFinset y.1).filter fun u => G.degree u ≠ 1)
        ((G.neighborFinset y.1).filter fun u => G.degree u = 1) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      rw [Finset.mem_filter] at h1 h2; exact h1.2 h2.2
    have huniv : ((G.neighborFinset y.1).filter fun u => G.degree u ≠ 1) ∪
        ((G.neighborFinset y.1).filter fun u => G.degree u = 1) = G.neighborFinset y.1 := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hc_sum := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree] at hc_sum
    have hex_y := hExact y.1 hy2
    rw [deg1Count] at hex_y
    have hmy := hMax y.1
    omega
  have hNotK_Y : ¬ (Fintype.card (Y : Set V) = k + 1 ∧
      ∀ a b : (Y : Set V), a ≠ b → H.Adj a b) := by
    rintro ⟨hc, hadj⟩
    apply hNotK
    let e : (Y : Set V) ≃ ({w : V | 2 ≤ G.degree w} : Set V) :=
      { toFun := fun z => ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
        invFun := fun z => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    refine ⟨?_, fun a b hab => hadj (e.symm a) (e.symm b) (fun h => hab (e.symm.injective h))⟩
    rw [← hc]
    exact (Fintype.card_congr e).symm
  have hS_indep_ex : ∃ S : Finset (Y : Set V), H.IsIndepSet (S : Set (Y : Set V)) ∧
      Fintype.card (Y : Set V) ≤ k * S.card := by
    by_cases hk1 : k = 1
    · have hle2 := card_le_two_of_connected_deg_le_one H hH_conn fun y => by
        have := hH_deg y; omega
      have hne2 : Fintype.card (Y : Set V) ≠ 2 := by
        intro h2
        apply hNotK_Y
        refine ⟨by rw [hk1, h2], fun a b hab => ?_⟩
        obtain ⟨p⟩ := hH_conn.preconnected a b
        cases p with
        | nil => exact (hab rfl).elim
        | @cons _ c _ hac _ =>
          have hcb : c = b := by
            by_contra hcne
            have hc1 : c ≠ a := (H.ne_of_adj hac).symm
            have h3 : 3 ≤ ({a, b, c} : Finset (Y : Set V)).card := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hcne)]
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto
            have hle3 : ({a, b, c} : Finset (Y : Set V)).card ≤ Fintype.card (Y : Set V) :=
              Finset.card_le_univ _
            omega
          exact hcb ▸ hac
      have hpos : 1 ≤ Fintype.card (Y : Set V) :=
        Fintype.card_pos_iff.mpr hH_conn.nonempty
      have hc1 : Fintype.card (Y : Set V) = 1 := by omega
      obtain ⟨y₀⟩ := hH_conn.nonempty
      refine ⟨{y₀}, ?_, ?_⟩
      · rw [H.isIndepSet_iff]; intro a ha b hb hab _
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        subst ha hb; exact (hab rfl).elim
      · rw [hk1, hc1, Finset.card_singleton]
    · by_cases hk2 : k = 2
      · have hnot_odd' : ¬ (Odd (Fintype.card (Y : Set V)) ∧ ∀ w : (Y : Set V), H.degree w = 2) := by
          rintro ⟨hodd, h2⟩
          apply hNotOddC
          let e : (Y : Set V) ≃ ({w : V | 2 ≤ G.degree w} : Set V) :=
            { toFun := fun z => ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
              invFun := fun z => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          refine ⟨hk2, (Fintype.card_congr e).symm ▸ hodd, fun a => ?_⟩
          have heq := h2 (e.symm a)
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at heq ⊢
          have hbij : ((G.induce {w : V | 2 ≤ G.degree w}).neighborFinset a).card =
              (H.neighborFinset (e.symm a)).card :=
            Finset.card_bij (fun w _ => e.symm w)
              (fun w hw => by rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw)
              (fun _ _ _ _ h => e.symm.injective h)
              (fun w hw => by
                rw [SimpleGraph.mem_neighborFinset] at hw
                exact ⟨e w, (SimpleGraph.mem_neighborFinset _ a (e w)).mpr
                  (show (G.induce {w : V | 2 ≤ G.degree w}).Adj a (e w) from hw),
                  e.symm_apply_apply w⟩)
          rw [hbij, heq]
        have hCol := two_colorable_of_connected_deg_le_two_not_odd_cycle H hH_conn
          (fun w => hk2 ▸ hH_deg w) hnot_odd'
        obtain ⟨S, hSind, hScard⟩ := exists_indepSet_two_mul_ge_card_of_twoColorable hCol
        exact ⟨S, hSind, hk2 ▸ hScard⟩
      · have hk3 : 3 ≤ k := by omega
        refine exists_indepSet_mul_ge_card_of_brooks H hk3 hH_deg fun c ⟨hc_card, hcliq⟩ => ?_
        apply hNotK_Y
        have hC_univ : (Finset.univ.filter fun v : (Y : Set V) => H.connectedComponentMk v = c) =
            Finset.univ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          obtain ⟨v₀, hv0⟩ := c.exists_rep
          rw [← hv0]; exact ConnectedComponent.eq.mpr (hH_conn.preconnected v v₀)
        rw [hC_univ, Finset.card_univ] at hc_card
        exact ⟨hc_card, fun a b hab =>
          hcliq a (by rw [hC_univ]; exact Finset.mem_univ a)
            b (by rw [hC_univ]; exact Finset.mem_univ b) hab⟩
  obtain ⟨S, hS_ind, hS_mul⟩ := hS_indep_ex
  let X : Finset V := Finset.univ \ Y
  have hX_deg1 : ∀ x ∈ X, G.degree x = 1 := fun x hx => by
    rw [Finset.mem_sdiff] at hx
    have hx_lt : G.degree x < 2 := by
      by_contra hge
      exact hx.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hx_pos : 1 ≤ G.degree x := by
      obtain ⟨y₀, hy0⟩ := hY_ne
      obtain ⟨p⟩ := hConn.preconnected x y₀
      cases p with
      | nil => exact (hx.2 hy0).elim
      | cons hadj _ =>
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset G x _).mpr hadj⟩
    omega
  have hx_nbr_in_Y : ∀ x ∈ X, ∃ y ∈ Y, G.Adj x y := fun x hx => by
    have hx1 := hX_deg1 x hx
    have hx1' := hx1
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx1
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x).card)
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨y, ?_, hy⟩
    by_contra hy_nY
    have hyX : y ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_nY⟩
    have hy1 := hX_deg1 y hyX
    obtain ⟨y₀, hy0⟩ := hY_ne
    obtain ⟨p, hp, _⟩ := hConn.exists_path_of_dist x y₀
    cases p with
    | nil => exact hy_nY ((Finset.mem_sdiff.mp hx).2 hy0 |>.elim)
    | @cons _ b _ hxb p1 =>
      have hby : b = y := eq_of_degree_eq_one_adj hx1' hxb hy
      subst hby
      cases p1 with
      | nil => exact hy_nY hy0
      | @cons _ c _ hyc _ =>
        have hcx : c = x := eq_of_degree_eq_one_adj hy1 hyc hy.symm
        subst hcx
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
        exact hnd.1 (Or.inr (Walk.start_mem_support _))
  let deg1Nbrs : V → Finset V := fun y => (G.neighborFinset y).filter fun x => G.degree x = 1
  have hdisj_fibers : Set.PairwiseDisjoint (Y : Set V) deg1Nbrs := by
    intro y₁ hy₁ y₂ hy₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx1 hx2
    exact hne (eq_of_degree_eq_one_adj hx1.2 hx1.1.symm hx2.1.symm)
  have hX_eq_biUnion : X = Y.biUnion deg1Nbrs := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hyY, hxy⟩ := hx_nbr_in_Y x hx
      exact Finset.mem_biUnion.mpr ⟨y, hyY, Finset.mem_filter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G y x).mpr hxy.symm, hX_deg1 x hx⟩⟩
    · intro hx
      obtain ⟨y, _, hx1⟩ := Finset.mem_biUnion.mp hx
      have hdeg := (Finset.mem_filter.mp hx1).2
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        have := (Finset.mem_filter.mp h).2; omega⟩
  have hX_card : X.card = Y.card * d₁ := by
    rw [hX_eq_biUnion, Finset.card_biUnion hdisj_fibers]
    have hconst : ∀ y ∈ Y, (deg1Nbrs y).card = d₁ := fun y hy => by
      have := hExact y (Finset.mem_filter.mp hy).2
      rw [deg1Count] at this; exact this
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hV_card : Fintype.card V = (d₁ + 1) * Y.card := by
    have hdisj_YX : Disjoint Y X :=
      Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
    have huniv_YX : Y ∪ X = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hc := congrArg Finset.card huniv_YX
    rw [Finset.card_union_of_disjoint hdisj_YX, Finset.card_univ, hX_card] at hc
    calc Fintype.card V = Y.card + Y.card * d₁ := hc.symm
      _ = (d₁ + 1) * Y.card := by ring
  -- Construct `D := S_G ∪ ((Y \ S_G).biUnion deg1Nbrs)`!
  let SG : Finset V := S.image Subtype.val
  have hSG_sub : SG ⊆ Y := fun a ha => by
    obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha; exact a'.2
  have hSG_card : SG.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  let DX : Finset V := (Y \ SG).biUnion deg1Nbrs
  let D : Finset V := SG ∪ DX
  have hdisj_SDX : Disjoint SG DX := by
    rw [Finset.disjoint_left]; intro y hy1 hy2
    obtain ⟨_, _, hx⟩ := Finset.mem_biUnion.mp hy2
    have hy2' := (Finset.mem_filter.mp (hSG_sub hy1)).2
    have hy1' := (Finset.mem_filter.mp hx).2
    omega
  have hDX_card : DX.card = (Y \ SG).card * d₁ := by
    rw [Finset.card_biUnion (hdisj_fibers.subset Finset.sdiff_subset)]
    have hconst : ∀ y ∈ Y \ SG, (deg1Nbrs y).card = d₁ := fun y hy => by
      have := hExact y (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
      rw [deg1Count] at this; exact this
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  have hD_ind : G.IsIndepSet (D : Set V) := by
    rw [G.isIndepSet_iff]
    intro a ha b hb hab hadj
    simp only [D, Finset.coe_union, Set.mem_union, Finset.mem_coe] at ha hb
    rcases ha with haS | haX <;> rcases hb with hbS | hbX
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp haS
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hbS
      exact (H.isIndepSet_iff.mp hS_ind) ha' hb' (fun h => hab (congrArg Subtype.val h)) hadj
    · obtain ⟨y, hy, hbx⟩ := Finset.mem_biUnion.mp hbX
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hbx
      have hay := eq_of_degree_eq_one_adj hbx.2 hadj.symm hbx.1.symm
      subst hay
      exact (Finset.mem_sdiff.mp hy).2 haS
    · obtain ⟨y, hy, hax⟩ := Finset.mem_biUnion.mp haX
      rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hax
      have hby := eq_of_degree_eq_one_adj hax.2 hadj hax.1.symm
      subst hby
      exact (Finset.mem_sdiff.mp hy).2 hbS
    · obtain ⟨_, _, hax⟩ := Finset.mem_biUnion.mp haX
      obtain ⟨_, _, hbx⟩ := Finset.mem_biUnion.mp hbX
      rw [Finset.mem_filter] at hax hbx
      have haX' : a ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        have := (Finset.mem_filter.mp h).2; omega⟩
      obtain ⟨y', hy'Y, hay'⟩ := hx_nbr_in_Y a haX'
      have hby' := eq_of_degree_eq_one_adj hax.2 hadj hay'
      subst hby'
      have := (Finset.mem_filter.mp hy'Y).2
      omega
  have hD_dom : G.IsDominating (D : Set V) := fun u => by
    by_cases huY : u ∈ Y
    · by_cases huS : u ∈ SG
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_left _ huS))
      · have huYS : u ∈ Y \ SG := Finset.mem_sdiff.mpr ⟨huY, huS⟩
        have hpos : 0 < (deg1Nbrs u).card := by
          have := hExact u (Finset.mem_filter.mp huY).2
          change (deg1Nbrs u).card = d₁ at this; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hxu : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_filter.mp hx).1
        exact Or.inr ⟨x, Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨u, huYS, hx⟩)), hxu⟩
    · have huX : u ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huY⟩
      obtain ⟨y, hyY, huy⟩ := hx_nbr_in_Y u huX
      by_cases hyS : y ∈ SG
      · exact Or.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_union_left _ hyS), huy⟩
      · have hu_mem : u ∈ DX := Finset.mem_biUnion.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyY, hyS⟩,
          Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G y u).mpr huy.symm, hX_deg1 u huX⟩⟩
        exact Or.inl (Finset.mem_coe.mpr (Finset.mem_union_right _ hu_mem))
  have hi_le : G.indepDominationNumber ≤ D.card :=
    indepDominationNumber_le_of_isIndepDominating G hD_ind hD_dom
  have hD_card : D.card = S.card + (Y.card - S.card) * d₁ := by
    rw [Finset.card_union_of_disjoint hdisj_SDX, hDX_card, Finset.card_sdiff_of_subset hSG_sub, hSG_card]
  have hY_coe : Fintype.card (Y : Set V) = Y.card := Fintype.card_coe Y
  rw [hY_coe] at hS_mul
  have hS_le_Y : S.card ≤ Y.card := by
    rw [← hSG_card]; exact Finset.card_le_card hSG_sub
  have h_sub : (d₁ - 1) * Y.card ≤ (d₁ - 1) * (k * S.card) :=
    Nat.mul_le_mul_left (d₁ - 1) hS_mul
  have h_id : k * D.card + (d₁ - 1) * (k * S.card) = k * (d₁ * Y.card) := by
    zify [hS_le_Y, hd1_pos] at hD_card ⊢
    rw [hD_card]
    ring
  have hkD_le : k * D.card ≤ (k * d₁ - d₁ + 1) * Y.card := by
    have hkd : d₁ ≤ k * d₁ := Nat.le_mul_of_pos_left d₁ hk_pos
    zify [hd1_pos, hkd] at h_sub h_id ⊢
    nlinarith [show (0 : ℤ) ≤ Y.card by omega]
  have hstep1 : (d₁ + 1) * k * G.indepDominationNumber ≤ (d₁ + 1) * (k * D.card) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left (d₁ + 1) (Nat.mul_le_mul_left k hi_le)
  have hstep2 : (d₁ + 1) * (k * D.card) ≤ (k * d₁ - d₁ + 1) * Fintype.card V := by
    calc (d₁ + 1) * (k * D.card)
        ≤ (d₁ + 1) * ((k * d₁ - d₁ + 1) * Y.card) := Nat.mul_le_mul_left (d₁ + 1) hkD_le
      _ = (k * d₁ - d₁ + 1) * ((d₁ + 1) * Y.card) := by ring
      _ = (k * d₁ - d₁ + 1) * Fintype.card V := by rw [← hV_card]
  have h_alg : k * d₁ - d₁ + 1 = (d₁ + 1) * k - (Δ - 1) := by
    have h1 : d₁ ≤ k * d₁ := Nat.le_mul_of_pos_left d₁ hk_pos
    have h2 : Δ - 1 ≤ (d₁ + 1) * k := by
      have hk_d : d₁ ≤ d₁ * k := Nat.le_mul_of_pos_right d₁ hk_pos
      have hsum : d₁ + k = Δ := by omega
      have : (d₁ + 1) * k = d₁ * k + k := by ring
      omega
    zify [h1, h2, show 1 ≤ Δ by omega]
    have hk_eq : (k : ℤ) = ↑Δ - ↑d₁ := by omega
    rw [hk_eq]
    ring
  rw [← h_alg]
  exact hstep1.trans hstep2

end LemmaAllD1

section SelectLemmas

/-- **Lemma 2.4** (`arXiv:2202.09594`, `lem:select`):
Let `G` be a connected graph with max degree `≤ Δ`, at least one vertex of degree `≥ 2`,
such that every vertex of degree `≥ 2` has at least one degree-`1` neighbor. If `d₁`
upper bounds `deg1Count G u` on all vertices of degree `≥ 2`, is achieved at some such
vertex, and strictly exceeds `deg1Count G u` at some vertex of degree `≥ 2`, then there
exists `v` of degree `≥ 2` with `Δ * (isoCount (G - N[v]) + 1) ≤ (Δ^2 / 4) * G.degree v`. -/
theorem lemma_select {V : Type*} [Fintype V] [DecidableEq V]
    {Δ d₁ : ℕ} (_hΔ : 4 ≤ Δ)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ v : V, G.degree v ≤ Δ)
    (hex2 : ∃ v : V, 2 ≤ G.degree v)
    (hHasDeg1 : ∀ u : V, 2 ≤ G.degree u → 1 ≤ deg1Count G u)
    (hd1_le : ∀ u : V, 2 ≤ G.degree u → deg1Count G u ≤ d₁)
    (hd1_ex : ∃ v : V, 2 ≤ G.degree v ∧ deg1Count G v = d₁)
    (hless : ∃ u : V, 2 ≤ G.degree u ∧ deg1Count G u < d₁) :
    ∃ v : V, 2 ≤ G.degree v ∧
      Δ * (isoCount (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) + 1) ≤
        (Δ ^ 2 / 4) * G.degree v := by
  classical
  have hGY_conn := connected_induce_deg_ge_two G hConn hex2
  obtain ⟨u₀, hu0_deg, hu0_lt⟩ := hless
  obtain ⟨v₀, hv0_deg, hv0_eq⟩ := hd1_ex
  let Y := ({w : V | 2 ≤ G.degree w} : Set V)
  obtain ⟨p⟩ := hGY_conn.preconnected ⟨u₀, hu0_deg⟩ ⟨v₀, hv0_deg⟩
  have hex_edge : ∃ (u v : V), 2 ≤ G.degree u ∧ 2 ≤ G.degree v ∧ G.Adj u v ∧
      deg1Count G u < d₁ ∧ deg1Count G v = d₁ := by
    have hfind : ∀ {a b : Y} (q : (G.induce Y).Walk a b),
        deg1Count G a.1 < d₁ → deg1Count G b.1 = d₁ →
        ∃ (u v : V), 2 ≤ G.degree u ∧ 2 ≤ G.degree v ∧ G.Adj u v ∧
          deg1Count G u < d₁ ∧ deg1Count G v = d₁ := by
      intro a b q
      induction q with
      | nil => intro ha hb; omega
      | @cons s t _ hst q' ih =>
        intro hs hb
        by_cases ht_eq : deg1Count G t.1 = d₁
        · exact ⟨s.1, t.1, s.2, t.2, hst, hs, ht_eq⟩
        · have ht_lt : deg1Count G t.1 < d₁ := Nat.lt_of_le_of_ne (hd1_le t.1 t.2) ht_eq
          exact ih ht_lt hb
    exact hfind p hu0_lt hv0_eq
  obtain ⟨u, v, hu2, hv2, huv, hu_lt, hv_eq⟩ := hex_edge
  refine ⟨v, hv2, ?_⟩
  let S_ge2 := (G.neighborFinset v).filter fun y => 2 ≤ G.degree y
  have hu_mem : u ∈ S_ge2 := Finset.mem_filter.mpr
    ⟨(SimpleGraph.mem_neighborFinset G v u).mpr huv.symm, hu2⟩
  have hpart := card_nbr_ge2_eq_degree_sub_deg1Count G hConn v hv2
  rw [hv_eq] at hpart
  change S_ge2.card + d₁ = G.degree v at hpart
  have hS_card : S_ge2.card = G.degree v - d₁ := by omega
  have hiso_le := isoCount_complClosedNbr_le_sum G hConn v hHasDeg1
  change isoCount (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) ≤ ∑ y ∈ S_ge2, deg1Count G y at hiso_le
  have hsum_le : ∑ y ∈ S_ge2, deg1Count G y ≤ d₁ * (G.degree v - d₁) - 1 := by
    rw [← Finset.add_sum_erase S_ge2 _ hu_mem]
    have hrest : ∑ y ∈ S_ge2.erase u, deg1Count G y ≤ (S_ge2.card - 1) * d₁ := by
      calc ∑ y ∈ S_ge2.erase u, deg1Count G y
          ≤ ∑ _y ∈ S_ge2.erase u, d₁ := Finset.sum_le_sum fun y hy =>
            hd1_le y (Finset.mem_filter.mp (Finset.erase_subset _ _ hy)).2
        _ = (S_ge2.card - 1) * d₁ := by
            rw [Finset.sum_const, Finset.card_erase_of_mem hu_mem, smul_eq_mul]
    have hSpos : 1 ≤ S_ge2.card := Finset.card_pos.mpr ⟨u, hu_mem⟩
    have hd1_pos : 1 ≤ d₁ := by omega
    have hprod_ge : 1 ≤ d₁ * S_ge2.card := Nat.mul_pos hd1_pos hSpos
    rw [← hS_card]
    zify [hSpos, hd1_pos, hprod_ge] at hrest hu_lt ⊢
    nlinarith
  have hd1_lt_deg : d₁ < G.degree v := by
    have hSpos : 1 ≤ S_ge2.card := Finset.card_pos.mpr ⟨u, hu_mem⟩
    omega
  have hprod_pos : 1 ≤ d₁ * (G.degree v - d₁) := by
    have : 1 ≤ d₁ := by omega
    have : 1 ≤ G.degree v - d₁ := by omega
    exact Nat.mul_pos ‹1 ≤ d₁› ‹1 ≤ G.degree v - d₁›
  have hiso_plus1 : isoCount (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) + 1 ≤
      d₁ * (G.degree v - d₁) := by omega
  have hmax_v : G.degree v ≤ Δ := hMax v
  have hquad : d₁ * (Δ - d₁) ≤ Δ ^ 2 / 4 := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 4)]
    have hle : d₁ ≤ Δ := by omega
    zify [hle]
    nlinarith [sq_nonneg ((Δ : ℤ) - 2 * d₁)]
  have hstep1 : Δ * (d₁ * (G.degree v - d₁)) ≤ (d₁ * (Δ - d₁)) * G.degree v := by
    have hd1_le_deg : d₁ ≤ G.degree v := by omega
    have hd1_le_D : d₁ ≤ Δ := by omega
    calc Δ * (d₁ * (G.degree v - d₁))
        = d₁ * (Δ * (G.degree v - d₁)) := by ring
      _ ≤ d₁ * ((Δ - d₁) * G.degree v) := Nat.mul_le_mul_left d₁ (by
          zify [hd1_le_deg, hd1_le_D] at hmax_v ⊢
          nlinarith)
      _ = (d₁ * (Δ - d₁)) * G.degree v := by ring
  calc Δ * (isoCount (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) + 1)
      ≤ Δ * (d₁ * (G.degree v - d₁)) := Nat.mul_le_mul_left Δ hiso_plus1
    _ ≤ (d₁ * (Δ - d₁)) * G.degree v := hstep1
    _ ≤ (Δ ^ 2 / 4) * G.degree v := Nat.mul_le_mul_right (G.degree v) hquad

/-- **Lemma 2.5** (`arXiv:2202.09594`, `lem:ineq`):
For positive integers `x < y` with `5 ≤ y`,
`(x * (y - x) + 1) * (y + 1) < x * (y + 1 - x) * y ∨ (x * (y - x) + 1) * (y + 1) < (x + 1) * (y - x) * y`. -/
theorem lemma_ineq {x y : ℕ} (_hx_pos : 1 ≤ x) (hxy : x < y) (hy5 : 5 ≤ y) :
    (x * (y - x) + 1) * (y + 1) < x * (y + 1 - x) * y ∨
    (x * (y - x) + 1) * (y + 1) < (x + 1) * (y - x) * y := by
  have hsum : 2 * ((x * (y - x) + 1) * (y + 1)) <
      x * (y + 1 - x) * y + (x + 1) * (y - x) * y := by
    zify [show x ≤ y by omega, show x ≤ y + 1 by omega] at _hx_pos hxy hy5 ⊢
    nlinarith [sq_nonneg (2 * (x : ℤ) - y), sq_nonneg ((y : ℤ) - 2)]
  omega

/-- Inductive helper for `lemma_select2`: for `5 ≤ y < Δ` and `1 ≤ x < y`,
there exists `1 ≤ x' < Δ` with `Δ * (x * (y - x) + 1) ≤ x' * (Δ - x') * y`. -/
private lemma lemma_ineq_iter : ∀ (k : ℕ) {Δ x y : ℕ},
    1 ≤ k → 5 ≤ y → y + k = Δ → 1 ≤ x → x < y →
    Δ * (x * (y - x) + 1) ≤ (Δ ^ 2 / 4) * y := by
  intro k
  induction k with
  | zero => intro _ _ _ h1; omega
  | @succ k ih =>
    intro Δ x y _ hy5 hsum hx_pos hxy
    have hD_step := lemma_ineq hx_pos hxy hy5
    have hquad_gen : ∀ a : ℕ, a ≤ Δ → a * (Δ - a) ≤ Δ ^ 2 / 4 := fun a ha => by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 4)]
      zify [ha]
      nlinarith [sq_nonneg ((Δ : ℤ) - 2 * a)]
    cases k with
    | zero =>
      have hDeq : Δ = y + 1 := by omega
      subst hDeq
      rcases hD_step with h1 | h2
      · have hq := hquad_gen x (by omega)
        calc (y + 1) * (x * (y - x) + 1)
            = (x * (y - x) + 1) * (y + 1) := by ring
          _ ≤ x * (y + 1 - x) * y := h1.le
          _ ≤ ((y + 1) ^ 2 / 4) * y := Nat.mul_le_mul_right y hq
      · have hq := hquad_gen (x + 1) (by omega)
        have hrew : (x + 1) * (y - x) = (x + 1) * (y + 1 - (x + 1)) := by
          rw [show y + 1 - (x + 1) = y - x by omega]
        calc (y + 1) * (x * (y - x) + 1)
            = (x * (y - x) + 1) * (y + 1) := by ring
          _ ≤ (x + 1) * (y - x) * y := h2.le
          _ = (x + 1) * (y + 1 - (x + 1)) * y := by rw [hrew]
          _ ≤ ((y + 1) ^ 2 / 4) * y := Nat.mul_le_mul_right y hq
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hD_pos : 0 < Δ := by omega
      rcases hD_step with h1 | h2
      · have ih1 := ih (Δ := Δ) (y := y + 1) hk1 (by omega : 5 ≤ y + 1) (by omega) hx_pos
          (by omega : x < y + 1)
        have hmul1 : Δ * (x * (y - x) + 1) * (y + 1) < x * (y + 1 - x) * y * Δ := by
          have : (x * (y - x) + 1) * (y + 1) * Δ < x * (y + 1 - x) * y * Δ :=
            Nat.mul_lt_mul_of_pos_right h1 hD_pos
          linarith [show Δ * (x * (y - x) + 1) * (y + 1) = (x * (y - x) + 1) * (y + 1) * Δ by ring]
        have hmul2 : x * (y + 1 - x) * y * Δ ≤ (Δ ^ 2 / 4) * y * (y + 1) := by
          have hlt : Δ * (x * (y + 1 - x)) ≤ Δ * (x * (y + 1 - x) + 1) :=
            Nat.mul_le_mul_left Δ (Nat.le_succ _)
          have := Nat.mul_le_mul_right y (hlt.trans ih1)
          linarith [show x * (y + 1 - x) * y * Δ = Δ * (x * (y + 1 - x)) * y by ring,
            show (Δ ^ 2 / 4) * y * (y + 1) = (Δ ^ 2 / 4) * (y + 1) * y by ring]
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hmul1 hmul2))
      · have ih2 := ih (Δ := Δ) (y := y + 1) hk1 (by omega : 5 ≤ y + 1) (by omega)
          (by omega : 1 ≤ x + 1) (by omega : x + 1 < y + 1)
        have hrew : (x + 1) * (y - x) = (x + 1) * (y + 1 - (x + 1)) := by
          rw [show y + 1 - (x + 1) = y - x by omega]
        have hmul1 : Δ * (x * (y - x) + 1) * (y + 1) < (x + 1) * (y - x) * y * Δ := by
          have : (x * (y - x) + 1) * (y + 1) * Δ < (x + 1) * (y - x) * y * Δ :=
            Nat.mul_lt_mul_of_pos_right h2 hD_pos
          linarith [show Δ * (x * (y - x) + 1) * (y + 1) = (x * (y - x) + 1) * (y + 1) * Δ by ring]
        have hmul2 : (x + 1) * (y - x) * y * Δ ≤ (Δ ^ 2 / 4) * y * (y + 1) := by
          have hlt : Δ * ((x + 1) * (y - x)) ≤ Δ * ((x + 1) * (y - x) + 1) :=
            Nat.mul_le_mul_left Δ (Nat.le_succ _)
          have hstep : Δ * ((x + 1) * (y - x) + 1) ≤ (Δ ^ 2 / 4) * (y + 1) := by
            rw [hrew]; exact ih2
          have := Nat.mul_le_mul_right y (hlt.trans hstep)
          linarith [show (x + 1) * (y - x) * y * Δ = Δ * ((x + 1) * (y - x)) * y by ring,
            show (Δ ^ 2 / 4) * y * (y + 1) = (Δ ^ 2 / 4) * (y + 1) * y by ring]
        exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le hmul1 hmul2))

/-- **Lemma 2.6** (`arXiv:2202.09594`, `lem:select2`):
If `4 ≤ Δ`, `0 < d₁`, `G` is connected with max degree `≤ Δ`, every vertex of degree `≥ 2`
has exactly `d₁` degree-`1` neighbors, and `v` has `2 ≤ G.degree v`, then whenever
`d₁ ∉ {(Δ + 1)/2, Δ/2}` or `G.degree v < Δ`, we have
`Δ * (isoCount (G - N[v]) + 1) ≤ (Δ^2 / 4) * G.degree v`,
except when `Δ = 5 ∧ G.degree v = 4 ∧ d₁ = 2`. -/
theorem lemma_select2 {V : Type*} [Fintype V] [DecidableEq V]
    {Δ d₁ : ℕ} (hΔ : 4 ≤ Δ) (hd1_pos : 1 ≤ d₁)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ v : V, G.degree v ≤ Δ)
    (hExact : ∀ u : V, 2 ≤ G.degree u → deg1Count G u = d₁)
    (v : V) (hv2 : 2 ≤ G.degree v)
    (hCond : (d₁ ≠ (Δ + 1) / 2 ∧ d₁ ≠ Δ / 2) ∨ G.degree v < Δ)
    (hNotEx : ¬ (Δ = 5 ∧ G.degree v = 4 ∧ d₁ = 2)) :
    Δ * (isoCount (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) + 1) ≤
      (Δ ^ 2 / 4) * G.degree v := by
  classical
  have hHasDeg1 : ∀ u : V, 2 ≤ G.degree u → 1 ≤ deg1Count G u := fun u hu => by
    rw [hExact u hu]; exact hd1_pos
  have hiso_eq := isoCount_complClosedNbr_eq_sum G hConn v hv2 hHasDeg1
  let S_ge2 := (G.neighborFinset v).filter fun u => 2 ≤ G.degree u
  have hpart := card_nbr_ge2_eq_degree_sub_deg1Count G hConn v hv2
  rw [hExact v hv2] at hpart
  change S_ge2.card + d₁ = G.degree v at hpart
  have hS_card : S_ge2.card = G.degree v - d₁ := by omega
  have hsum : ∑ y ∈ S_ge2, deg1Count G y = d₁ * (G.degree v - d₁) := by
    rw [Finset.sum_congr rfl fun y hy => hExact y (Finset.mem_filter.mp hy).2,
      Finset.sum_const, hS_card, smul_eq_mul, mul_comm]
  rw [hiso_eq, hsum]
  set y := G.degree v
  have hy_le : y ≤ Δ := hMax v
  by_cases hdy : y ≤ d₁
  · have hsub0 : y - d₁ = 0 := by omega
    rw [hsub0, Nat.mul_zero, zero_add, Nat.mul_one]
    have hD_le : Δ ≤ Δ ^ 2 / 4 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 4)]
      nlinarith
    have : Δ ≤ (Δ ^ 2 / 4) * 2 := by omega
    nlinarith
  · have hxy : d₁ < y := by omega
    by_cases hyD : y = Δ
    · have hmid : d₁ ≠ (Δ + 1) / 2 ∧ d₁ ≠ Δ / 2 :=
        hCond.elim id (fun h => absurd h (not_lt_of_ge hyD.ge))
      rw [hyD] at *
      have hquad_strict : d₁ * (Δ - d₁) + 1 ≤ Δ ^ 2 / 4 := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 4)]
        have hgap : 2 ≤ Int.natAbs ((Δ : ℤ) - 2 * d₁) := by
          rcases Nat.even_or_odd Δ with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hm1 : d₁ ≠ m := by have := hmid.2; omega
            omega
          · have hm1 : d₁ ≠ m + 1 := by have := hmid.1; omega
            have hm2 : d₁ ≠ m := by have := hmid.2; omega
            omega
        have hsq : (4 : ℤ) ≤ ((Δ : ℤ) - 2 * d₁) ^ 2 := by
          zify at hgap
          nlinarith [sq_abs ((Δ : ℤ) - 2 * d₁)]
        zify [show d₁ ≤ Δ by omega] at hsq ⊢
        nlinarith
      calc Δ * (d₁ * (Δ - d₁) + 1)
          ≤ Δ * (Δ ^ 2 / 4) := Nat.mul_le_mul_left Δ hquad_strict
        _ = (Δ ^ 2 / 4) * Δ := mul_comm _ _
    · have hy_lt_D : y < Δ := by omega
      by_cases h1 : d₁ = 1 ∨ d₁ = y - 1
      · have heq_y : d₁ * (y - d₁) + 1 = y := by
          rcases h1 with rfl | h_ym
          · omega
          · rw [h_ym, show y - (y - 1) = 1 by omega, mul_one]; omega
        rw [heq_y]
        have hD_le : Δ ≤ Δ ^ 2 / 4 := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < 4)]
          nlinarith
        exact Nat.mul_le_mul_right y hD_le
      · have hd1_ge2 : 2 ≤ d₁ := by omega
        have hd1_le_y2 : d₁ + 2 ≤ y := by omega
        have hy4 : 4 ≤ y := by omega
        by_cases hy4_eq : y = 4
        · have hd1_2 : d₁ = 2 := by omega
          rw [hy4_eq, hd1_2]
          have hD6 : 6 ≤ Δ := by
            have hne5 : Δ ≠ 5 := fun h => hNotEx ⟨h, hy4_eq, hd1_2⟩
            omega
          have h4mod : 4 * (Δ ^ 2 / 4) + Δ ^ 2 % 4 = Δ ^ 2 := Nat.div_add_mod (Δ ^ 2) 4
          have h4rem : Δ ^ 2 % 4 < 4 := Nat.mod_lt _ (by omega)
          have h5_le : 5 * Δ ≤ Δ ^ 2 - 3 := by
            zify [show 3 ≤ Δ ^ 2 by nlinarith] at hD6 ⊢
            nlinarith
          have hgoal : Δ * (2 * (4 - 2) + 1) ≤ (Δ ^ 2 / 4) * 4 := by
            have : 5 * Δ ≤ (Δ ^ 2 / 4) * 4 := by omega
            linarith [show Δ * (2 * (4 - 2) + 1) = 5 * Δ by ring]
          exact hgoal
        · have hy5 : 5 ≤ y := by omega
          exact lemma_ineq_iter (Δ - y) (by omega) hy5 (by omega) hd1_pos hxy

end SelectLemmas

section StarBlocks

/-- Gluing `Δ`-special blocks around a shared non-cycle cut vertex `v`:
If `G` is connected and covered by induced blocks `C j` (`j : ι`), each containing `v` with
`(C j) \ {v}` pairwise disjoint and closed under `G`-neighbors avoiding `v`, each `G.induce (C j)`
is `Δ`-special, and `¬ InCycle (G.induce (C j)) ⟨v, hv_in j⟩` for every `j`,
then `G` itself is `Δ`-special. -/
theorem isDeltaSpecial_of_star_blocks {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (v : V)
    {ι : Type*} [Fintype ι] (C : ι → Finset V)
    (hv_in : ∀ j : ι, v ∈ C j)
    (hcover : ∀ w : V, w ≠ v → ∃ j : ι, w ∈ C j)
    (_hdisj : ∀ j i : ι, j ≠ i → ∀ w : V, w ≠ v → w ∈ C j → w ∉ C i)
    (hclosed : ∀ j : ι, ∀ a ∈ (C j : Set V), a ≠ v → ∀ b : V, G.Adj a b → b ∈ (C j : Set V))
    (hSp_blocks : ∀ j : ι, IsDeltaSpecial Δ (G.induce (C j : Set V)))
    (hv_nC_blocks : ∀ j : ι, ¬ InCycle (G.induce (C j : Set V)) ⟨v, hv_in j⟩) :
    IsDeltaSpecial Δ G := by
  classical
  have hv_nC : ¬ InCycle G v := by
    rintro ⟨w, hvw, p_raw⟩
    let G' := G.deleteEdges ({s(v, w)} : Set (Sym2 V))
    obtain ⟨p_raw'⟩ := p_raw
    let q := p_raw'.toPath
    have hq_path := q.property
    have hne_vw : v ≠ w := G.ne_of_adj hvw
    have hex_step : ∃ w' : V, G'.Adj v w' ∧ ∃ q' : G'.Walk w' w, v ∉ q'.support := by
      have extract_q : ∀ {a b : V} (r : G'.Walk a b), r.IsPath → a ≠ b →
          ∃ w' : V, G'.Adj a w' ∧ ∃ q' : G'.Walk w' b, a ∉ q'.support := by
        intro a b r hr hne
        cases r with
        | nil => exact (hne rfl).elim
        | @cons _ w' _ haw' q' =>
          have hnd := hr.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          exact ⟨w', haw', q', hnd.1⟩
      exact extract_q q.val hq_path hne_vw
    obtain ⟨w', hvw', q', hv_nmem⟩ := hex_step
    have hvw'_adj : G.Adj v w' := (SimpleGraph.deleteEdges_adj.mp hvw').1
    have hw'_ne_v : w' ≠ v := hvw'_adj.ne'
    obtain ⟨j, hw'j⟩ := hcover w' hw'_ne_v
    have hstay : ∀ {s t : V} (r : G'.Walk s t),
        v ∉ r.support → s ∈ C j → ∀ u ∈ r.support, u ∈ C j := by
      intro s t r hnv hs u hu
      induction r with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hu
        subst hu; exact hs
      | @cons a b _ hab _ ihr =>
        rw [Walk.support_cons, List.mem_cons] at hnv hu
        have hav : a ≠ v := fun h => hnv (Or.inl h.symm)
        have hnv' : v ∉ _ := fun h => hnv (Or.inr h)
        have habG : G.Adj a b := by rw [SimpleGraph.deleteEdges_adj] at hab; exact hab.1
        have hbC : b ∈ C j := hclosed j a hs hav b habG
        rcases hu with rfl | hu'
        · exact hs
        · exact ihr hnv' hbC hu'
    have hsupp_in : ∀ u ∈ q'.support, u ∈ C j := hstay q' hv_nmem hw'j
    have hwj : w ∈ C j := hsupp_in w (Walk.end_mem_support q')
    let Cj' := (G.induce (C j : Set V)).deleteEdges
      ({s(⟨v, hv_in j⟩, ⟨w, hwj⟩)} : Set (Sym2 (C j : Set V)))
    have lift_del : ∀ {s t : V} (r : G'.Walk s t) (hs : s ∈ C j) (ht : t ∈ C j),
        (∀ u ∈ r.support, u ∈ C j) → Cj'.Walk ⟨s, hs⟩ ⟨t, ht⟩ := by
      intro s t r hs ht hr_in
      induction r with
      | nil => exact .nil
      | @cons a b _ hab r'' ihr =>
        have hbC := hr_in b (List.mem_cons_of_mem _ (Walk.start_mem_support _))
        have hstep : Cj'.Adj ⟨a, hs⟩ ⟨b, hbC⟩ := by
          rw [SimpleGraph.deleteEdges_adj]
          rw [SimpleGraph.deleteEdges_adj] at hab
          refine ⟨hab.1, fun heq => hab.2 ?_⟩
          rw [Set.mem_singleton_iff] at heq ⊢
          exact congrArg (Sym2.map Subtype.val) heq
        exact .cons hstep (ihr hbC ht fun u hu => hr_in u (List.mem_cons_of_mem _ hu))
    have hstep0 : Cj'.Adj ⟨v, hv_in j⟩ ⟨w', hw'j⟩ := by
      rw [SimpleGraph.deleteEdges_adj]
      rw [SimpleGraph.deleteEdges_adj] at hvw'
      refine ⟨hvw'.1, fun heq => hvw'.2 ?_⟩
      rw [Set.mem_singleton_iff] at heq ⊢
      exact congrArg (Sym2.map Subtype.val) heq
    have hcycle_j : InCycle (G.induce (C j : Set V)) ⟨v, hv_in j⟩ :=
      ⟨⟨w, hwj⟩, hvw, ⟨.cons hstep0 (lift_del q' hw'j hwj hsupp_in)⟩⟩
    exact hv_nC_blocks j hcycle_j
  have hInC : ∀ j : ι, ∀ x : (C j : Set V),
      InCycle (G.induce (C j : Set V)) x ↔ InCycle G x.1 :=
    fun j => inCycle_induce_of_closed v hv_nC (C j : Set V) (hv_in j) (hclosed j)
  refine ⟨hConn, ?_, ?_, ?_⟩
  · intro x hx
    have hx_ne : x ≠ v := fun h => hv_nC (h ▸ hx)
    obtain ⟨j, hxj⟩ := hcover x hx_ne
    have h1 := (hInC j ⟨x, hxj⟩).mpr hx
    have hdeg_j := (hSp_blocks j).2.1 ⟨x, hxj⟩ h1
    rw [← hdeg_j, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ => ⟨w, hclosed j x hxj hx_ne w
        ((SimpleGraph.mem_neighborFinset G x w).mp ‹_›)⟩)
      (fun w hw => by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact hw)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun w hw => ⟨w.1, (SimpleGraph.mem_neighborFinset G x w.1).mpr
        ((SimpleGraph.mem_neighborFinset (G.induce (C j : Set V)) ⟨x, hxj⟩ w).mp hw), Subtype.eta w _⟩)
  · intro a b hab
    by_cases hav : a = v
    · have hbv : b ≠ v := (hav ▸ hab).ne'
      obtain ⟨j, hbj⟩ := hcover b hbv
      rcases (hSp_blocks j).2.2.1 ⟨a, hav ▸ hv_in j⟩ ⟨b, hbj⟩ hab with haC | hbC
      · exact Or.inl ((hInC j _).mp haC)
      · exact Or.inr ((hInC j _).mp hbC)
    · obtain ⟨j, haj⟩ := hcover a hav
      have hbj := hclosed j a haj hav b hab
      rcases (hSp_blocks j).2.2.1 ⟨a, haj⟩ ⟨b, hbj⟩ hab with haC | hbC
      · exact Or.inl ((hInC j _).mp haC)
      · exact Or.inr ((hInC j _).mp hbC)
  · intro cG
    let X : Set V := {w : V | InCycle G w}
    let GX := G.induce X
    obtain ⟨x₀, hx0⟩ := cG.exists_rep
    have hx0_ne : x₀.1 ≠ v := fun h => hv_nC (h ▸ x₀.2)
    obtain ⟨j, hx0_j⟩ := hcover x₀.1 hx0_ne
    let G_j := G.induce (C j : Set V)
    let X_j : Set (C j : Set V) := {w : (C j : Set V) | InCycle G_j w}
    let GX_j := G_j.induce X_j
    let c_j := GX_j.connectedComponentMk ⟨⟨x₀.1, hx0_j⟩, (hInC j ⟨x₀.1, hx0_j⟩).mpr x₀.2⟩
    set C_G := Finset.univ.filter fun w : V =>
      ∃ hw : InCycle G w, GX.connectedComponentMk ⟨w, hw⟩ = cG
    set C_j := Finset.univ.filter fun w : (C j : Set V) =>
      ∃ hw : InCycle G_j w, GX_j.connectedComponentMk ⟨w, hw⟩ = c_j
    have hCG_in_j : ∀ w ∈ C_G, w ∈ C j := fun w hw => by
      obtain ⟨hwG, hwc⟩ := (Finset.mem_filter.mp hw).2
      obtain ⟨q⟩ := ConnectedComponent.exact (hwc.trans hx0.symm)
      have liftJ : ∀ {s t : X} (r : GX.Walk s t), t.1 ∈ C j → s.1 ∈ C j := by
        intro s t r ht
        induction r with
        | nil => exact ht
        | @cons a b _ hab _ ihr =>
          have hb := ihr ht
          have hbv : b.1 ≠ v := fun h => hv_nC (h ▸ b.2)
          exact hclosed j b.1 hb hbv a.1 hab.symm
      exact liftJ q hx0_j
    have himg : C_j.image Subtype.val = C_G := by
      ext w
      rw [Finset.mem_image]
      constructor
      · rintro ⟨w', hw', rfl⟩
        obtain ⟨hwj, hw_cj⟩ := (Finset.mem_filter.mp hw').2
        have hwG := (hInC j w').mp hwj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwG, ?_⟩
        rw [← hx0]
        apply ConnectedComponent.eq.mpr
        obtain ⟨q⟩ := ConnectedComponent.exact hw_cj
        let phi : GX_j →g GX :=
          { toFun := fun z => ⟨z.1.1, (hInC j z.1).mp z.2⟩
            map_rel' := fun h => h }
        exact ⟨q.map phi⟩
      · intro hw
        have hw_j : w ∈ C j := hCG_in_j w hw
        obtain ⟨hwG, hw_c⟩ := (Finset.mem_filter.mp hw).2
        have hw_inj := (hInC j ⟨w, hw_j⟩).mpr hwG
        refine ⟨⟨w, hw_j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_inj, ?_⟩, rfl⟩
        apply ConnectedComponent.eq.mpr
        obtain ⟨q⟩ := ConnectedComponent.exact (hw_c.trans hx0.symm)
        have hq_in : ∀ {s t : X} (r : GX.Walk s t) (ht : t.1 ∈ C j),
            ∃ hs : s.1 ∈ C j, GX_j.Reachable
              ⟨⟨s.1, hs⟩, (hInC j ⟨s.1, hs⟩).mpr s.2⟩
              ⟨⟨t.1, ht⟩, (hInC j ⟨t.1, ht⟩).mpr t.2⟩ := by
          intro s t r
          induction r with
          | nil => intro ht; exact ⟨ht, Reachable.refl _⟩
          | @cons a b _ hab _ ihr =>
            intro hd
            obtain ⟨hb, hrec⟩ := ihr hd
            have hbv : b.1 ≠ v := fun h => hv_nC (h ▸ b.2)
            have ha := hclosed j b.1 hb hbv a.1 hab.symm
            exact ⟨ha, (show GX_j.Adj ⟨⟨a.1, ha⟩, (hInC j _).mpr a.2⟩
              ⟨⟨b.1, hb⟩, (hInC j _).mpr b.2⟩ from hab).reachable.trans hrec⟩
        exact (hq_in q hx0_j).2
    have hcard_eq : C_j.card = C_G.card := by
      rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective]
    rcases (hSp_blocks j).2.2.2 c_j with ⟨hcj, hcliq⟩ | ⟨hcj, hcliq⟩ | ⟨h4, hodd, h3, hreg⟩
    · left
      refine ⟨hcard_eq.symm.trans hcj, fun a ha b hb hab => ?_⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp (himg.symm ▸ ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hb)
      exact hcliq a' ha' b' hb' (fun h => hab (congrArg Subtype.val h))
    · right; left
      refine ⟨hcard_eq.symm.trans hcj, fun a ha b hb hab => ?_⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp (himg.symm ▸ ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hb)
      exact hcliq a' ha' b' hb' (fun h => hab (congrArg Subtype.val h))
    · right; right
      refine ⟨h4, hcard_eq ▸ hodd, hcard_eq ▸ h3, fun a ha => ?_⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp (himg.symm ▸ ha)
      have ha_ne_v : a'.1 ≠ v := fun h => hv_nC (h ▸ (Finset.mem_filter.mp ha).2.1)
      rw [← hreg a' ha']
      refine Finset.card_bij (fun w hw => ⟨w, hclosed j a'.1 a'.2 ha_ne_v w
          (SimpleGraph.mem_neighborFinset G a'.1 w |>.mp (Finset.mem_filter.mp hw).1)⟩)
        (fun w hw => by
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
          exact ⟨hw.1, (hInC j _).mpr hw.2⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun w hw => by
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
          exact ⟨w.1, Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G a'.1 w.1).mpr hw.1, (hInC j w).mp hw.2⟩,
            Subtype.eta w _⟩)

end StarBlocks

end IndepDomination
