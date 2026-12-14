module

public import IndepDomination.ComponentCount

@[expose] public section

namespace IndepDomination

open SimpleGraph Finset

section Helpers

/-- Main inductive weight coefficient `cA(Δ)`: `5` when `Δ = 5`, `⌊Δ² / 4⌋` otherwise. -/
def cA (Δ : ℕ) : ℕ := if Δ = 5 then 5 else Δ ^ 2 / 4

/-- Secondary weight coefficient `cB(Δ)`: `4` when `Δ = 5`, `Δ` otherwise. -/
def cB (Δ : ℕ) : ℕ := if Δ = 5 then 4 else Δ

lemma cA_eq_of_ne_five {Δ : ℕ} (h : Δ ≠ 5) : cA Δ = Δ ^ 2 / 4 := by simp [cA, h]
lemma cB_eq_of_ne_five {Δ : ℕ} (h : Δ ≠ 5) : cB Δ = Δ := by simp [cB, h]

/-- Computable graph obtained by deleting all edges incident to `v` except `s(v, u)`. -/
def starDelGraph {V : Type*} (G : SimpleGraph V) (v u : V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ ¬ ((a = v ∧ b ≠ u) ∨ (b = v ∧ a ≠ u))
  symm := ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩

instance instDecidableRelStarDelGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) :
    DecidableRel (starDelGraph G v u).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- `starDelGraph G v u` is isomorphic to `G.deleteEdges {e | ∃ x, x ≠ u ∧ G.Adj v x ∧ e = s(v, x)}`. -/
def starDelGraphIsoDeleteEdges {V : Type*} (G : SimpleGraph V) (v u : V) :
    starDelGraph G v u ≃g G.deleteEdges {e : Sym2 V | ∃ x, x ≠ u ∧ G.Adj v x ∧ e = s(v, x)} where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    change (G.Adj a b ∧ ¬ (SimpleGraph.fromEdgeSet
      {e : Sym2 V | ∃ x, x ≠ u ∧ G.Adj v x ∧ e = s(v, x)}).Adj a b) ↔
      G.Adj a b ∧ ¬ ((a = v ∧ b ≠ u) ∨ (b = v ∧ a ≠ u))
    rw [SimpleGraph.fromEdgeSet_adj _]
    constructor
    · rintro ⟨hab, hn⟩
      refine ⟨hab, ?_⟩
      rintro (⟨rfl, hbu⟩ | ⟨rfl, hau⟩)
      · exact hn ⟨⟨b, hbu, hab, rfl⟩, hab.ne⟩
      · exact hn ⟨⟨a, hau, hab.symm, Sym2.eq_swap⟩, hab.ne⟩
    · rintro ⟨hab, hn⟩
      refine ⟨hab, ?_⟩
      rintro ⟨⟨z, hzu, _, heq⟩, _⟩
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn (Or.inl ⟨rfl, hzu⟩)
      · exact hn (Or.inr ⟨rfl, hzu⟩)

lemma indepDominationNumber_le_starDel {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V} (hvu : G.Adj v u) :
    G.indepDominationNumber ≤ (starDelGraph G v u).indepDominationNumber := by
  classical
  have h1 := indepDominationNumber_le_deleteEdges_except G v u hvu
  exact le_trans h1 (indepDominationNumber_congr (starDelGraphIsoDeleteEdges G v u).symm).le

lemma degree_starDelGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v u x : V) :
    (starDelGraph G v u).degree x ≤ G.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun y hy => by
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    exact hy.1

lemma card_edgeFinset_starDelGraph_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v u z : V} (hvz : G.Adj v z) (hzu : z ≠ u) :
    (starDelGraph G v u).edgeFinset.card < G.edgeFinset.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun e h => ?_, fun heq => ?_⟩)
  · rw [SimpleGraph.mem_edgeFinset] at h ⊢
    induction e using Sym2.ind with | _ x y => exact h.1
  · have hm : s(v, z) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvz
    rw [← heq, SimpleGraph.mem_edgeFinset] at hm
    exact hm.2 (Or.inl ⟨rfl, hzu⟩)

/-- Induced subgraphs have at most as many edges as the ambient graph. -/
lemma card_edgeFinset_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val)
    (fun e he => by
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ a b => exact he)
    (fun e₁ _ e₂ _ heq => Sym2.map.injective Subtype.val_injective heq)

/-- Degree in an induced subgraph is at most degree in the ambient graph. -/
lemma degree_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : (S : Set V)) :
    (G.induce (S : Set V)).degree x ≤ G.degree x.1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn Subtype.val
    (fun y hy => (SimpleGraph.mem_neighborFinset G x.1 y.1).mpr
      ((SimpleGraph.mem_neighborFinset (G.induce (S : Set V)) x y).mp hy))
    (fun _ _ _ _ h => Subtype.ext h)

lemma cB_le_cA {Δ : ℕ} (hΔ : 4 ≤ Δ) : cB Δ ≤ cA Δ := by
  by_cases h5 : Δ = 5
  · subst h5; simp [cA, cB]
  · rw [cA_eq_of_ne_five h5, cB_eq_of_ne_five h5, Nat.le_div_iff_mul_le (by omega : 0 < 4)]
    nlinarith

lemma cB_iso_le_cA_deg {Δ iso d : ℕ} (hΔ : 4 ≤ Δ)
    (h : Δ * (iso + 1) ≤ (Δ ^ 2 / 4) * d) :
    cB Δ * (iso + 1) ≤ cA Δ * d := by
  by_cases h5 : Δ = 5
  · subst h5
    simp only [cA, cB, ↓reduceIte] at h ⊢
    omega
  · rw [cA_eq_of_ne_five h5, cB_eq_of_ne_five h5]
    exact h

lemma all_d1_bound_to_main {Δ d₁ : ℕ} (hΔ : 4 ≤ Δ)
    (hd1_pos : 1 ≤ d₁) (hd1_lt : d₁ < Δ)
    (hNot52 : ¬ (Δ = 5 ∧ d₁ = 2)) :
    (cA Δ + cB Δ) * ((d₁ + 1) * (Δ - d₁) - (Δ - 1)) ≤ cA Δ * ((d₁ + 1) * (Δ - d₁)) := by
  have h1 : 1 ≤ Δ - d₁ := by omega
  have h3 : d₁ ≤ d₁ * (Δ - d₁) := Nat.le_mul_of_pos_right _ h1
  have hprod : Δ - 1 < (d₁ + 1) * (Δ - d₁) := by
    have hadd : Δ = d₁ + (Δ - d₁) := (Nat.add_sub_cancel' (le_of_lt hd1_lt)).symm
    have h2 : Δ - d₁ ≤ 1 * (Δ - d₁) := by omega
    have hle : Δ ≤ (d₁ + 1) * (Δ - d₁) := by
      calc Δ = d₁ + (Δ - d₁) := hadd
        _ ≤ d₁ * (Δ - d₁) + 1 * (Δ - d₁) := Nat.add_le_add h3 h2
        _ = (d₁ + 1) * (Δ - d₁) := by ring
    omega
  by_cases h5 : Δ = 5
  · subst h5
    simp only [cA, cB, ↓reduceIte]
    have : d₁ = 1 ∨ d₁ = 3 ∨ d₁ = 4 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num
  · rw [cA_eq_of_ne_five h5, cB_eq_of_ne_five h5]
    by_cases h4 : Δ = 4
    · subst h4
      have : d₁ = 1 ∨ d₁ = 2 ∨ d₁ = 3 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num
    · have hD6 : 6 ≤ Δ := by omega
      set q := Δ ^ 2 / 4
      have hquad : 4 * ((d₁ + 1) * (Δ - d₁)) ≤ (Δ + 1) ^ 2 := by
        zify [show d₁ ≤ Δ by omega]
        nlinarith [sq_nonneg ((Δ : ℤ) + 1 - 2 * (d₁ + 1))]
      have hmul_div : Δ ^ 2 - 1 ≤ 4 * q := by
        rcases Nat.even_or_odd Δ with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have : (m + m) ^ 2 = 4 * (m * m) := by ring
          dsimp [q]; omega
        · have : (2 * m + 1) ^ 2 = 4 * (m * m + m) + 1 := by ring
          dsimp [q]; omega
      zify [show Δ - 1 ≤ (d₁ + 1) * (Δ - d₁) by exact le_of_lt hprod,
            show 1 ≤ Δ by omega,
            show 1 ≤ Δ ^ 2 by nlinarith,
            show d₁ ≤ Δ by omega] at hmul_div hquad ⊢
      have hmul1 : 4 * ((Δ : ℤ) * ((d₁ : ℤ) + 1) * ((Δ : ℤ) - d₁)) ≤ (Δ : ℤ) * (Δ + 1) ^ 2 := by
        calc 4 * ((Δ : ℤ) * ((d₁ : ℤ) + 1) * ((Δ : ℤ) - d₁))
            = (Δ : ℤ) * (4 * ((↑d₁ + 1) * (↑Δ - ↑d₁))) := by ring
          _ ≤ (Δ : ℤ) * (Δ + 1) ^ 2 := mul_le_mul_of_nonneg_left hquad (by omega)
      have hmul2 : (Δ : ℤ) * (Δ + 1) ^ 2 ≤ (4 * (q : ℤ) + 4 * Δ) * (Δ - 1) := by
        have hdiff : ((Δ : ℤ) ^ 2 - 1 + 4 * Δ) * (Δ - 1) - (Δ : ℤ) * (Δ + 1) ^ 2 =
            (Δ : ℤ) ^ 2 - 6 * Δ + 1 := by ring
        have hpos : (0 : ℤ) ≤ (Δ : ℤ) ^ 2 - 6 * Δ + 1 := by
          nlinarith [show (6 : ℤ) ≤ Δ by exact_mod_cast hD6]
        nlinarith [show (0 : ℤ) ≤ Δ - 1 by omega]
      have key : (Δ : ℤ) * ((d₁ : ℤ) + 1) * ((Δ : ℤ) - d₁) ≤
          ((q : ℤ) + Δ) * (Δ - 1) := by linarith
      nlinarith

lemma main_step_via_complClosedNbr {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (hIH : (cA Δ + cB Δ) * (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}).indepDominationNumber ≤
      cA Δ * Fintype.card {u : V | u ≠ v ∧ ¬ G.Adj v u} +
      cB Δ * numSpecialComp Δ (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}))
    (hSpec : numSpecialComp Δ (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) =
      isoCount (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}))
    (hIso : cB Δ * (isoCount (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}) + 1) ≤ cA Δ * G.degree v) :
    (cA Δ + cB Δ) * G.indepDominationNumber ≤ cA Δ * Fintype.card V := by
  classical
  let R : Finset V := Finset.univ.filter fun u => u ≠ v ∧ ¬ G.Adj v u
  have hcompl : Fintype.card {u : V | u ≠ v ∧ ¬ G.Adj v u} + G.degree v + 1 = Fintype.card V := by
    let Nv : Finset V := insert v (G.neighborFinset v)
    have hdisj : Disjoint R Nv := Finset.disjoint_left.mpr fun u hu hnu => by
      rw [Finset.mem_filter] at hu
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hnu
      rcases hnu with rfl | hadj
      · exact hu.2.1 rfl
      · exact hu.2.2 hadj
    have hunion : R ∪ Nv = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, SimpleGraph.mem_neighborFinset, Nv, R]
      tauto
    have hcard_Nv : Nv.card = G.degree v + 1 := by
      rw [Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self G v),
        SimpleGraph.card_neighborFinset_eq_degree]
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hcard_Nv] at hsum
    have hR : Fintype.card {u : V | u ≠ v ∧ ¬ G.Adj v u} = R.card := by
      simp [Fintype.card_subtype, R]
    omega
  have hi := indepDominationNumber_le_induce_compl_closedNbr_add_one G v
  rw [hSpec] at hIH
  nlinarith

/-- In a connected graph containing a vertex of degree `≥ 2`, every edge has at least one endpoint
of degree `≥ 2`. -/
lemma adj_deg_ge_two_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hex2 : ∃ w : V, 2 ≤ G.degree w)
    {a b : V} (hab : G.Adj a b) :
    2 ≤ G.degree a ∨ 2 ≤ G.degree b := by
  by_contra h
  push Not at h
  obtain ⟨ha1, hb1⟩ := h
  have ha_deg1 : G.degree a = 1 := by
    have hpos : 0 < (G.neighborFinset a).card :=
      Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G a b).mpr hab⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos
    omega
  have hb_deg1 : G.degree b = 1 := by
    have hpos : 0 < (G.neighborFinset b).card :=
      Finset.card_pos.mpr ⟨a, (SimpleGraph.mem_neighborFinset G b a).mpr hab.symm⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos
    omega
  have hnb_a : ∀ x : V, G.Adj a x → x = b := fun x hax =>
    eq_of_degree_eq_one_adj ha_deg1 hax hab
  have hnb_b : ∀ x : V, G.Adj b x → x = a := fun x hbx =>
    eq_of_degree_eq_one_adj hb_deg1 hbx hab.symm
  have hreach_ab : ∀ {x : V}, G.Reachable a x → x = a ∨ x = b := fun hr => by
    obtain ⟨q⟩ := hr
    have walk_ab : ∀ {u z : V} (r : G.Walk u z), (u = a ∨ u = b) → (z = a ∨ z = b) := by
      intro u z r
      induction r with
      | nil => exact id
      | @cons s t _ hst _ ih =>
        intro hs
        apply ih
        rcases hs with rfl | rfl
        · exact Or.inr (hnb_a t hst)
        · exact Or.inl (hnb_b t hst)
    exact walk_ab q (Or.inl rfl)
  obtain ⟨w, hw2⟩ := hex2
  cases hreach_ab (hConn.preconnected a w) with
  | inl hwa => have ha2 : 2 ≤ G.degree a := hwa ▸ hw2; omega
  | inr hwb => have hb2 : 2 ≤ G.degree b := hwb ▸ hw2; omega

/-- If `x` is not in any cycle of `K`, then no path in `K - s(z, w)` from `z` to `w`
(where `K.Adj z w` and `z, w ≠ x`) can pass through `x`. -/
lemma not_mem_path_of_not_inCycle {W : Type*} {K : SimpleGraph W}
    {x z w : W} (hx : ¬ InCycle K x) (hzw : K.Adj z w) (hzx : z ≠ x) (hwx : w ≠ x)
    {r : (K.deleteEdges ({s(z, w)} : Set (Sym2 W))).Walk z w} (hr : r.IsPath) :
    x ∉ r.support := by
  have aux : ∀ {a b : W} (q : (K.deleteEdges ({s(z, w)} : Set (Sym2 W))).Walk a b)
      (hax : a ≠ x), b = w → q.IsPath →
      (K.induce {y : W | y ≠ x}).Reachable ⟨z, hzx⟩ ⟨a, hax⟩ →
      x ∉ q.support := by
    intro a b q
    induction q with
    | nil =>
      intro _ hbw _ _; simp only [Walk.support_nil, List.mem_singleton]
      exact fun heq => hwx (hbw ▸ heq.symm)
    | @cons a t _ hat q' ih =>
      intro hax hbw hq hr_za hmem
      rw [Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with h | hmem'
      · exact hax h.symm
      · by_cases htx : t = x
        · cases q' with
          | nil => exact hwx (htx ▸ hbw).symm
          | @cons _ t' _ hxt' q'' =>
            have hxt'_eq : x ≠ t' := fun heq => (K.ne_of_adj hxt'.1) (htx ▸ heq)
            have hx_not_q'' : x ∉ q''.support := by
              have hnd := hq.support_nodup
              rw [Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons] at hnd
              exact fun hx_in => hnd.2.1 (htx ▸ hx_in)
            have hne_at' : a ≠ t' := by
              have hnd := hq.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              intro heq
              apply hnd.1
              rw [heq, Walk.support_cons]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
            have ht'x : t' ≠ x := hxt'_eq.symm
            have hq''_avoid : (K.induce {y : W | y ≠ x}).Reachable ⟨t', ht'x⟩ ⟨w, hwx⟩ := by
              have lift : ∀ {u₁ u₂ : W} (r₀ : (K.deleteEdges {s(z, w)}).Walk u₁ u₂),
                  x ∉ r₀.support → ∀ (h₁ : u₁ ≠ x) (h₂ : u₂ ≠ x),
                  (K.induce {y : W | y ≠ x}).Reachable ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ := by
                intro u₁ u₂ r₀
                induction r₀ with
                | nil => intro _ _ _; exact Reachable.refl _
                | @cons c d _ hcd r₁ ih₁ =>
                  intro hnx h₁ _
                  rw [Walk.support_cons, List.mem_cons, not_or] at hnx
                  have hd_x : d ≠ x := fun heq => hnx.2 (heq ▸ Walk.start_mem_support _)
                  exact (show (K.induce {y : W | y ≠ x}).Adj ⟨c, h₁⟩ ⟨d, hd_x⟩ from hcd.1).reachable.trans
                    (ih₁ hnx.2 hd_x _)
              subst hbw
              exact lift q'' hx_not_q'' ht'x hwx
            have hzw_avoid : (K.induce {y : W | y ≠ x}).Reachable ⟨z, hzx⟩ ⟨w, hwx⟩ :=
              (show (K.induce {y : W | y ≠ x}).Adj ⟨z, hzx⟩ ⟨w, hwx⟩ from hzw).reachable
            have hconn_at' : (K.induce {y : W | y ≠ x}).Reachable ⟨a, hax⟩ ⟨t', ht'x⟩ :=
              hr_za.symm.trans (hzw_avoid.trans hq''_avoid.symm)
            have hax' : K.Adj x a := htx ▸ hat.1.symm
            have hxt'_K : K.Adj x t' := htx ▸ hxt'.1
            exact hx (inCycle_of_two_nbrs_reachable hax' hxt'_K hne_at' hconn_at')
        · have hr_zt : (K.induce {y : W | y ≠ x}).Reachable ⟨z, hzx⟩ ⟨t, htx⟩ :=
            hr_za.trans (show (K.induce {y : W | y ≠ x}).Adj ⟨a, hax⟩ ⟨t, htx⟩ from hat.1).reachable
          exact ih htx hbw hq.of_cons hr_zt hmem'
  exact aux r hzx rfl hr (Reachable.refl _)

/-- Transferring `IsDeltaSpecial` across induced subgraphs with identical internal edges. -/
lemma isDeltaSpecial_induce_of_sub {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (C : Finset V) (heq : ∀ a ∈ C, ∀ b ∈ C, H.Adj a b ↔ G.Adj a b)
    (hSp : IsDeltaSpecial Δ (H.induce (C : Set V))) :
    IsDeltaSpecial Δ (G.induce (C : Set V)) := by
  let e : H.induce (C : Set V) ≃g G.induce (C : Set V) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} => (heq a.1 a.2 b.1 b.2).symm }
  exact (isDeltaSpecial_congr e).mp hSp

/-- Transferring `¬ InCycle` across induced subgraphs with identical internal edges. -/
lemma not_inCycle_induce_of_sub {V : Type*} [Fintype V] [DecidableEq V]
    {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (C : Finset V) (x : (C : Set V)) (heq : ∀ a ∈ C, ∀ b ∈ C, H.Adj a b ↔ G.Adj a b)
    (hnC : ¬ InCycle (H.induce (C : Set V)) x) :
    ¬ InCycle (G.induce (C : Set V)) x := by
  let e : H.induce (C : Set V) ≃g G.induce (C : Set V) :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {a b} => (heq a.1 a.2 b.1 b.2).symm }
  intro hc
  exact hnC ((inCycle_congr e x).mpr hc)

end Helpers

section ClaimOne

/-- Helper in Claim 1 (`clm:degree1`): if for some `u ∈ N_G(v)`, the `Δ`-special component `C_u`
of `starDelGraph G v u` contains a neighbor `x ≠ u` of `v`, then `starDelGraph G x v` resolves via IH
or contradicts `¬ IsDeltaSpecial Δ G`. -/
private lemma claim1_subbranch_a {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (_hΔ : 4 ≤ Δ)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ w : V, G.degree w ≤ Δ)
    (hNotSp : ¬ IsDeltaSpecial Δ G)
    (v u x : V) (hvx : G.Adj v x) (hxu : x ≠ u)
    (hIH : ∀ H : SimpleGraph V, [DecidableRel H.Adj] →
      H.edgeFinset.card < G.edgeFinset.card →
      (∀ w : V, H.degree w ≤ Δ) →
      (cA Δ + cB Δ) * H.indepDominationNumber ≤ cA Δ * Fintype.card V + cB Δ * numSpecialComp Δ H)
    (c_u : (starDelGraph G v u).ConnectedComponent)
    (hC_sp : IsDeltaSpecial Δ ((starDelGraph G v u).induce (compVerts (starDelGraph G v u) c_u : Set V)))
    (hC_ge2 : 2 ≤ (compVerts (starDelGraph G v u) c_u).card)
    (hx_in : x ∈ compVerts (starDelGraph G v u) c_u) :
    (cA Δ + cB Δ) * G.indepDominationNumber ≤ cA Δ * Fintype.card V := by
  let H_u := starDelGraph G v u
  let C_u : Finset V := compVerts H_u c_u
  have hx_lt_Delta : (H_u.induce (C_u : Set V)).degree ⟨x, hx_in⟩ < Δ := by
    have h1 : (H_u.induce (C_u : Set V)).degree ⟨x, hx_in⟩ ≤ H_u.degree x := degree_induce_le H_u C_u _
    have h2 : H_u.degree x < G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw => ?_, fun heq => ?_⟩)
      · rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1
      · have hv_mem : v ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x v).mpr hvx.symm
        rw [← heq, SimpleGraph.mem_neighborFinset] at hv_mem
        exact hv_mem.2 (Or.inr ⟨rfl, hxu⟩)
    have h3 := hMax x
    omega
  have hx_nC : ¬ InCycle (H_u.induce (C_u : Set V)) ⟨x, hx_in⟩ := fun hc => by
    have hd_C := hC_sp.2.1 ⟨x, hx_in⟩ hc
    dsimp only [C_u, H_u] at hd_C hx_lt_Delta
    omega
  have hx_C_nbr_inC : ∀ z : (C_u : Set V), (H_u.induce (C_u : Set V)).Adj ⟨x, hx_in⟩ z →
      InCycle (H_u.induce (C_u : Set V)) z := fun z hxz => by
    rcases hC_sp.2.2.1 ⟨x, hx_in⟩ z hxz with hc | hc
    · exact (hx_nC hc).elim
    · exact hc
  have hx_pos_C : ∃ z : (C_u : Set V), (H_u.induce (C_u : Set V)).Adj ⟨x, hx_in⟩ z := by
    obtain ⟨w, hwC, hwx⟩ := Finset.exists_mem_ne hC_ge2 x
    obtain ⟨p⟩ := hC_sp.1.preconnected ⟨x, hx_in⟩ ⟨w, hwC⟩
    cases p with
    | nil => exact (hwx rfl).elim
    | @cons _ z _ hxz _ => exact ⟨z, hxz⟩
  let G' := starDelGraph G x v
  have hF_nonempty : ∃ z₀ : V, z₀ ≠ v ∧ G.Adj x z₀ := by
    obtain ⟨z₀, hz₀⟩ := hx_pos_C
    have hne : z₀.1 ≠ v := fun heq => hz₀.2 (Or.inr ⟨heq, hxu⟩)
    exact ⟨z₀.1, hne, hz₀.1⟩
  obtain ⟨z₀, hz0_nv, hxz0⟩ := hF_nonempty
  have hG'_lt : G'.edgeFinset.card < G.edgeFinset.card :=
    card_edgeFinset_starDelGraph_lt G hxz0 hz0_nv
  have hG'_max : ∀ w : V, G'.degree w ≤ Δ := fun w => le_trans (degree_starDelGraph_le G x v w) (hMax w)
  have hiso_G' : isoCount G' = 0 := by
    rw [isoCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hd0
    by_cases hwx : w = x
    · have hpos : 0 < (G'.neighborFinset x).card :=
        Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G' x v).mpr ⟨hvx.symm, by tauto⟩⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos
      rw [hwx] at hd0
      omega
    · by_cases hwv : w = v
      · have hpos : 0 < (G'.neighborFinset v).card :=
          Finset.card_pos.mpr ⟨x, (SimpleGraph.mem_neighborFinset G' v x).mpr ⟨hvx, by tauto⟩⟩
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos
        rw [hwv] at hd0
        omega
      · by_cases hxadj : G.Adj x w
        · have hw_Cu : w ∈ C_u := by
            have hadj_Hu : H_u.Adj x w := ⟨hxadj, by
              rintro (⟨hxv, _⟩ | ⟨hwv', _⟩)
              · exact (G.ne_of_adj hvx) hxv.symm
              · exact hwv hwv'⟩
            exact mem_compVerts.mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj_Hu).symm.trans
              (mem_compVerts.mp hx_in))
          have hinc := hx_C_nbr_inC ⟨w, hw_Cu⟩ ⟨hxadj, by
            rintro (⟨hxv, _⟩ | ⟨hwv', _⟩)
            · exact (G.ne_of_adj hvx) hxv.symm
            · exact hwv hwv'⟩
          have hdeg_C := hC_sp.2.1 ⟨w, hw_Cu⟩ hinc
          have hsub2 : ((H_u.induce (C_u : Set V)).neighborFinset ⟨w, hw_Cu⟩).image Subtype.val ⊆
              insert x (G'.neighborFinset w) := fun y hy => by
            obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
            by_cases hyx : y'.1 = x
            · exact Finset.mem_insert.mpr (Or.inl hyx)
            · rw [SimpleGraph.mem_neighborFinset] at hy'
              refine Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G' w y'.1).mpr
                ⟨hy'.1, by
                  rintro (⟨h1, _⟩ | ⟨h2, _⟩)
                  · exact hwx h1
                  · exact hyx h2⟩)
          have hc2 := Finset.card_le_card hsub2
          rw [Finset.card_image_of_injective _ Subtype.val_injective,
            SimpleGraph.card_neighborFinset_eq_degree, hdeg_C] at hc2
          have := Finset.card_insert_le x (G'.neighborFinset w)
          rw [SimpleGraph.card_neighborFinset_eq_degree, hd0] at this
          omega
        · have hdeg_eq : G'.degree w = G.degree w := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext y; simp only [SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.1, fun h => ⟨h, by
              rintro (⟨h1, _⟩ | ⟨h2, _⟩)
              · exact hwx h1
              · exact hxadj (h2 ▸ h.symm)⟩⟩
          have hpos_G : 0 < G.degree w := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            obtain ⟨p⟩ := hConn.preconnected w x
            cases p with
            | nil => exact (hwx rfl).elim
            | @cons _ z _ hwz _ =>
              exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset G w z).mpr hwz⟩
          omega
  by_cases hsp0 : numSpecialComp Δ G' = 0
  · have hi_le := indepDominationNumber_le_starDel G hvx.symm
    have hIH' := hIH G' hG'_lt hG'_max
    rw [hsp0, Nat.mul_zero, add_zero] at hIH'
    exact le_trans (Nat.mul_le_mul_left _ hi_le) hIH'
  · exfalso
    have hlt_iso : isoCount G' < numSpecialComp Δ G' := by omega
    obtain ⟨c', _, hC'_sp⟩ := exists_nontrivial_special_comp_of_iso_lt G' hlt_iso
    let C' : Finset V := compVerts G' c'
    change IsDeltaSpecial Δ (G'.induce (C' : Set V)) at hC'_sp
    have hCu_nbr_avoid : ∀ z : (C_u : Set V), (H_u.induce (C_u : Set V)).Adj ⟨x, hx_in⟩ z →
        InCycle G' z.1 ∧ G'.degree z.1 < Δ ∧ z.1 ∉ C' := fun z hxz => by
      have hzx_ne : z ≠ ⟨x, hx_in⟩ := ((H_u.induce (C_u : Set V)).ne_of_adj hxz).symm
      have hinc_C := hx_C_nbr_inC z hxz
      obtain ⟨w, hzw, hreach⟩ := hinc_C
      have hwx_ne : w ≠ ⟨x, hx_in⟩ := fun heq => by
        subst heq
        exact hx_nC ⟨z, hxz, (Sym2.eq_swap : s(z, ⟨x, hx_in⟩) = s(⟨x, hx_in⟩, z)) ▸ hreach.symm⟩
      obtain ⟨p_raw⟩ := hreach
      let p := p_raw.toPath
      have hx_notin : ⟨x, hx_in⟩ ∉ p.1.support :=
        not_mem_path_of_not_inCycle hx_nC hzw hzx_ne hwx_ne p.property
      have hG'_edge_safe : ∀ {a b : (C_u : Set V)}, a ≠ ⟨x, hx_in⟩ → b ≠ ⟨x, hx_in⟩ →
          (H_u.induce (C_u : Set V)).Adj a b → G'.Adj a.1 b.1 := fun ha hb hab =>
        ⟨hab.1, by
          rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact ha (Subtype.ext h1)
          · exact hb (Subtype.ext h2)⟩
      have hG'zw : G'.Adj z.1 w.1 := hG'_edge_safe hzx_ne hwx_ne hzw
      have hp_G' : (G'.deleteEdges {s(z.1, w.1)}).Reachable z.1 w.1 := by
        have lift_w : ∀ {a b : (C_u : Set V)}
            (q : ((H_u.induce (C_u : Set V)).deleteEdges {s(z, w)}).Walk a b),
            ⟨x, hx_in⟩ ∉ q.support →
            (G'.deleteEdges {s(z.1, w.1)}).Reachable a.1 b.1 := by
          intro a b q
          induction q with
          | nil => intro _; exact Reachable.refl _
          | @cons s t _ hst _ ih =>
            intro hmem
            rw [Walk.support_cons, List.mem_cons, not_or] at hmem
            have hsx : s ≠ ⟨x, hx_in⟩ := fun h => hmem.1 h.symm
            have htx : t ≠ ⟨x, hx_in⟩ := fun h => hmem.2 (h ▸ Walk.start_mem_support _)
            have hadj : (G'.deleteEdges {s(z.1, w.1)}).Adj s.1 t.1 := by
              refine ⟨hG'_edge_safe hsx htx hst.1, fun he => hst.2 ?_⟩
              rw [SimpleGraph.fromEdgeSet_adj _] at he
              rw [SimpleGraph.fromEdgeSet_adj _]
              refine ⟨Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr ?_), hst.1.ne⟩
              rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
              rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
              · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
            exact hadj.reachable.trans (ih hmem.2)
        exact lift_w p.1 hx_notin
      have hInC_G' : InCycle G' z.1 := ⟨w.1, hG'zw, hp_G'⟩
      have hzw_nv : z.1 ≠ v := fun heq => hxz.2 (Or.inr ⟨heq, hxu⟩)
      have hG'_deg : G'.degree z.1 < Δ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hlt_G : (G'.neighborFinset z.1).card < G.degree z.1 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy => ?_, fun heq => ?_⟩)
          · rw [SimpleGraph.mem_neighborFinset] at hy ⊢; exact hy.1
          · have hx_mem : x ∈ G.neighborFinset z.1 :=
              (SimpleGraph.mem_neighborFinset G z.1 x).mpr hxz.1.symm
            rw [← heq, SimpleGraph.mem_neighborFinset] at hx_mem
            exact hx_mem.2 (Or.inr ⟨rfl, hzw_nv⟩)
        have := hMax z.1
        omega
      have hz_notin : z.1 ∉ C' := fun hz_in => by
        have hw_in : w.1 ∈ C' := mem_compVerts.mpr
          ((ConnectedComponent.connectedComponentMk_eq_of_adj hG'zw).symm.trans (mem_compVerts.mp hz_in))
        have hG'_inC_C' : InCycle (G'.induce (C' : Set V)) ⟨z.1, hz_in⟩ := by
          have lift_C' : ∀ {a b : V} (q : (G'.deleteEdges {s(z.1, w.1)}).Walk a b),
              G'.connectedComponentMk a = c' →
              ∀ (ha : a ∈ C') (hb : b ∈ C'),
              ((G'.induce (C' : Set V)).deleteEdges {s(⟨z.1, hz_in⟩, ⟨w.1, hw_in⟩)}).Reachable
                ⟨a, ha⟩ ⟨b, hb⟩ := by
            intro a b q
            induction q with
            | nil => intro _ _ _; exact Reachable.refl _
            | @cons s t _ hst _ ih =>
              intro hca ha hb
              have hct : G'.connectedComponentMk t = c' :=
                (ConnectedComponent.connectedComponentMk_eq_of_adj hst.1).symm.trans hca
              have ht_in : t ∈ C' := mem_compVerts.mpr hct
              have hadj : ((G'.induce (C' : Set V)).deleteEdges
                  {s(⟨z.1, hz_in⟩, ⟨w.1, hw_in⟩)}).Adj ⟨s, ha⟩ ⟨t, ht_in⟩ := by
                refine ⟨hst.1, fun he => hst.2 ?_⟩
                rw [SimpleGraph.fromEdgeSet_adj _] at he
                rw [SimpleGraph.fromEdgeSet_adj _]
                refine ⟨Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr ?_), hst.1.ne⟩
                rw [Set.mem_singleton_iff, Sym2.eq_iff] at he
                rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
                · exact Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
              exact hadj.reachable.trans (ih hct ht_in hb)
          obtain ⟨q⟩ := hp_G'
          exact ⟨⟨w.1, hw_in⟩, hG'zw, lift_C' q (mem_compVerts.mp hz_in) hz_in hw_in⟩
        have hdeg_C' := hC'_sp.2.1 ⟨z.1, hz_in⟩ hG'_inC_C'
        have hle_z := degree_induce_le G' C' ⟨z.1, hz_in⟩
        dsimp only [C', G'] at hdeg_C' hle_z hG'_deg
        omega
      exact ⟨hInC_G', hG'_deg, hz_notin⟩
    have hz_all_nC' : ∀ z : V, z ≠ v → G.Adj x z → z ∉ C' := fun z hzv hxz => by
      have hadj_Hu : H_u.Adj x z := ⟨hxz, by
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact (G.ne_of_adj hvx) h1.symm
        · exact hzv h2⟩
      have hz_Cu : z ∈ C_u := mem_compVerts.mpr
        ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj_Hu).symm.trans (mem_compVerts.mp hx_in))
      exact (hCu_nbr_avoid ⟨z, hz_Cu⟩ hadj_Hu).2.2
    have hC'_ne_univ : C' ≠ Finset.univ := fun heq => by
      obtain ⟨z, hxz⟩ := hx_pos_C
      exact (hCu_nbr_avoid z hxz).2.2 (heq ▸ Finset.mem_univ z.1)
    have hx_in_C' : x ∈ C' := by
      obtain ⟨w₀, hw0⟩ := (by
        obtain ⟨a, ha⟩ := c'.exists_rep
        exact ⟨a, mem_compVerts.mpr ha⟩ : C'.Nonempty)
      obtain ⟨w₁, hw1⟩ : ∃ w₁ : V, w₁ ∉ C' := by
        by_contra hall; push Not at hall
        exact hC'_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨p⟩ := hConn.preconnected w₀ w₁
      have find_cross : ∀ {a b : V} (q : G.Walk a b), a ∈ C' → b ∉ C' →
          ∃ y₁ ∈ C', ∃ y₂ ∉ C', G.Adj y₁ y₂ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact (hb ha).elim
        | @cons s t _ hst _ ih =>
          intro hs hb
          by_cases ht : t ∈ C'
          · exact ih ht hb
          · exact ⟨s, hs, t, ht, hst⟩
      obtain ⟨y₁, hy1_C', y₂, hy2_nC', hy12⟩ := find_cross p hw0 hw1
      have hcut : (y₁ = x ∧ y₂ ≠ v) ∨ (y₂ = x ∧ y₁ ≠ v) := by
        by_contra hok
        exact hy2_nC' (mem_compVerts.mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj
          (show G'.Adj y₁ y₂ from ⟨hy12, hok⟩)).symm.trans (mem_compVerts.mp hy1_C')))
      rcases hcut with ⟨rfl, _⟩ | ⟨rfl, hy1_nv⟩
      · exact hy1_C'
      · exact (hz_all_nC' y₁ hy1_nv hy12.symm hy1_C').elim
    have hno_cross_Cu : v ∉ C_u ∧ ∀ w : V, w ≠ x → G.Adj v w → w ∉ C_u := by
      have step_from_path : ∀ {a b : (C_u : Set V)} (q : (H_u.induce (C_u : Set V)).Walk a b),
          q.IsPath → a = ⟨x, hx_in⟩ → b.1 ≠ x →
          ∃ z : V, H_u.Adj x z ∧ G'.Reachable z b.1 := by
        intro a b q hq ha hb
        cases q with
        | nil => exact (hb (congrArg Subtype.val ha ▸ rfl)).elim
        | @cons _ z _ hxz r =>
          have hnd := hq.support_nodup
          rw [Walk.support_cons, List.nodup_cons] at hnd
          have hax : a.1 = x := congrArg Subtype.val ha
          have lift_G' : ∀ {c d : (C_u : Set V)} (r₀ : (H_u.induce (C_u : Set V)).Walk c d),
              ⟨x, hx_in⟩ ∉ r₀.support → G'.Reachable c.1 d.1 := by
            intro c d r₀
            induction r₀ with
            | nil => intro _; exact Reachable.refl _
            | @cons s t _ hst _ ih =>
              intro hmem
              rw [Walk.support_cons, List.mem_cons, not_or] at hmem
              have hsx : s.1 ≠ x := fun h => hmem.1 (Subtype.ext h.symm)
              have htx : t.1 ≠ x := fun h => hmem.2 ((Subtype.ext h : t = ⟨x, hx_in⟩) ▸ Walk.start_mem_support _)
              have hadj : G'.Adj s.1 t.1 := ⟨hst.1, by
                rintro (⟨h1, _⟩ | ⟨h2, _⟩)
                · exact hsx h1
                · exact htx h2⟩
              exact hadj.reachable.trans (ih hmem.2)
          exact ⟨z.1, by rw [← hax]; exact hxz, lift_G' r (ha ▸ hnd.1)⟩
      have path_from_x_in_Cu : ∀ y ∈ C_u, y ≠ x →
          ∃ z : V, H_u.Adj x z ∧ G'.Reachable z y := fun y hy hyx => by
        obtain ⟨p_raw⟩ := hC_sp.1.preconnected ⟨x, hx_in⟩ ⟨y, hy⟩
        exact step_from_path p_raw.toPath.1 p_raw.toPath.property rfl hyx
      have hvx' : G'.Adj v x := ⟨hvx, by
        rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact (G.ne_of_adj hvx) h1
        · exact h2 rfl⟩
      have hv_notin : v ∉ C_u := fun hv_in => by
        obtain ⟨z, hxz, hrzv⟩ := path_from_x_in_Cu v hv_in (G.ne_of_adj hvx)
        have hz_nv : z ≠ v := fun heq => hxz.2 (Or.inr ⟨heq, hxu⟩)
        have hz_C' : z ∈ C' := mem_compVerts.mpr
          ((ConnectedComponent.eq.mpr (hrzv.trans hvx'.reachable)).trans (mem_compVerts.mp hx_in_C'))
        exact hz_all_nC' z hz_nv hxz.1 hz_C'
      refine ⟨hv_notin, fun w hwx hvw hw_in => ?_⟩
      obtain ⟨z, hxz, hrzw⟩ := path_from_x_in_Cu w hw_in hwx
      have hz_nv : z ≠ v := fun heq => hxz.2 (Or.inr ⟨heq, hxu⟩)
      have hwv' : G'.Adj w v := ⟨hvw.symm, by
        rintro (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact hwx h1
        · exact (G.ne_of_adj hvx) h2⟩
      have hz_C' : z ∈ C' := mem_compVerts.mpr
        ((ConnectedComponent.eq.mpr (hrzw.trans (hwv'.reachable.trans hvx'.reachable))).trans
          (mem_compVerts.mp hx_in_C'))
      exact hz_all_nC' z hz_nv hxz.1 hz_C'
    have hclosed_Cu : ∀ a ∈ (C_u : Set V), a ≠ x → ∀ b : V, G.Adj a b → b ∈ (C_u : Set V) := by
      intro a ha hax b hab
      have hadj_Hu : H_u.Adj a b := ⟨hab, by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact hno_cross_Cu.1 ha
        · exact hno_cross_Cu.2 a hax hab.symm ha⟩
      exact mem_compVerts.mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj_Hu).symm.trans
        (mem_compVerts.mp ha))
    have hclosed_C' : ∀ a ∈ (C' : Set V), a ≠ x → ∀ b : V, G.Adj a b → b ∈ (C' : Set V) := by
      intro a ha hax b hab
      have hadj_G' : G'.Adj a b := ⟨hab, by
        rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · exact hax h1
        · exact hz_all_nC' a h2 (h1 ▸ hab.symm) ha⟩
      exact mem_compVerts.mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj_G').symm.trans
        (mem_compVerts.mp ha))
    have hdisj_CC' : ∀ w : V, w ≠ x → w ∈ C_u → w ∉ C' := fun w hwx hw_Cu hw_C' => by
      obtain ⟨p⟩ := hC'_sp.1.preconnected ⟨w, hw_C'⟩ ⟨x, hx_in_C'⟩
      have hit_x : ∀ {a b : (C' : Set V)} (q : (G'.induce (C' : Set V)).Walk a b),
          a.1 ∈ C_u → a.1 ≠ x → b.1 = x → False := by
        intro a b q
        induction q with
        | nil => intro _ hax hbx; exact hax hbx
        | @cons s t _ hst _ ih =>
          intro hs_Cu hsx hbx
          have ht_Cu : t.1 ∈ C_u := hclosed_Cu s.1 hs_Cu hsx t.1 hst.1
          by_cases htx : t.1 = x
          · have hs_nv : s.1 ≠ v := fun hsv => hno_cross_Cu.1 (hsv ▸ hs_Cu)
            exact hst.2 (Or.inr ⟨htx, hs_nv⟩)
          · exact ih ht_Cu htx hbx
      exact hit_x p hw_Cu hwx rfl
    have hcover_CC' : ∀ w : V, w ≠ x → w ∈ C_u ∨ w ∈ C' := fun w hwx => by
      by_cases hw_Cu : w ∈ C_u
      · exact Or.inl hw_Cu
      · right
        obtain ⟨p⟩ := hConn.preconnected w x
        have enter_via_x : ∀ {a b : V} (q : G.Walk a b), a ∉ C_u → b = x →
            G'.Reachable a x := by
          intro a b q
          induction q with
          | nil => intro _ hbx; subst hbx; exact Reachable.refl _
          | @cons s t _ hst _ ih =>
            intro ha hbx
            by_cases ht_Cu : t ∈ C_u
            · have htx : t = x := by
                by_contra hne
                exact ha (hclosed_Cu t ht_Cu hne s hst.symm)
              have hadj_sx : G'.Adj s x := ⟨htx ▸ hst, by
                rintro (⟨hsx, _⟩ | ⟨_, hsv⟩)
                · exact (G.ne_of_adj hst) (hsx.trans htx.symm)
                · have hadj_Hu : H_u.Adj x s := ⟨htx ▸ hst.symm, by
                    rintro (⟨h1, _⟩ | ⟨h2, _⟩)
                    · exact (G.ne_of_adj hvx) h1.symm
                    · exact hsv h2⟩
                  exact ha (mem_compVerts.mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj
                    hadj_Hu).symm.trans (mem_compVerts.mp hx_in)))⟩
              exact hadj_sx.reachable
            · have hsx : s ≠ x := fun h => ha (h ▸ hx_in)
              have htx' : t ≠ x := fun h => ht_Cu (h ▸ hx_in)
              have hadj_st : G'.Adj s t := ⟨hst, by
                rintro (⟨h1, _⟩ | ⟨h2, _⟩)
                · exact hsx h1
                · exact htx' h2⟩
              exact hadj_st.reachable.trans (ih ht_Cu hbx)
        exact mem_compVerts.mpr ((ConnectedComponent.eq.mpr (enter_via_x p hw_Cu rfl)).trans
          (mem_compVerts.mp hx_in_C'))
    have heq_Cu : ∀ a ∈ C_u, ∀ b ∈ C_u, H_u.Adj a b ↔ G.Adj a b := fun a ha b hb =>
      ⟨fun h => h.1, fun h => ⟨h, by
        rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact hno_cross_Cu.1 ha
        · exact hno_cross_Cu.1 hb⟩⟩
    have heq_C' : ∀ a ∈ C', ∀ b ∈ C', G'.Adj a b ↔ G.Adj a b := fun a ha b hb =>
      ⟨fun h => h.1, fun h => ⟨h, by
        rintro (⟨rfl, hbv⟩ | ⟨rfl, hav⟩)
        · exact hz_all_nC' b hbv h hb
        · exact hz_all_nC' a hav h.symm ha⟩⟩
    have hx_deg1_C' : (G'.induce (C' : Set V)).degree ⟨x, hx_in_C'⟩ ≤ 1 := by
      refine le_trans (degree_induce_le G' C' _) ?_
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : G'.neighborFinset x ⊆ ({v} : Finset V) := fun y hy => by
        rw [SimpleGraph.mem_neighborFinset] at hy
        rw [Finset.mem_singleton]
        by_contra hyv
        exact hy.2 (Or.inl ⟨rfl, hyv⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_singleton v).le
    have hx_nC_C' : ¬ InCycle (G'.induce (C' : Set V)) ⟨x, hx_in_C'⟩ := fun hc => by
      have := two_le_degree_of_inCycle _ hc; omega
    let blocks : Bool → Finset V := fun b => if b then C_u else C'
    have hSp_G : IsDeltaSpecial Δ G := by
      refine isDeltaSpecial_of_star_blocks G hConn x blocks ?_ ?_ ?_ ?_ ?_ ?_
      · intro j; cases j
        · exact hx_in_C'
        · exact hx_in
      · intro w hwx
        rcases hcover_CC' w hwx with hw | hw
        · exact ⟨true, hw⟩
        · exact ⟨false, hw⟩
      · intro j i hij w hwx hwj hwi
        cases j <;> cases i
        · exact (hij rfl).elim
        · exact hdisj_CC' w hwx hwi hwj
        · exact hdisj_CC' w hwx hwj hwi
        · exact (hij rfl).elim
      · intro j a ha hax b hab
        cases j
        · exact hclosed_C' a ha hax b hab
        · exact hclosed_Cu a ha hax b hab
      · intro j
        cases j
        · exact isDeltaSpecial_induce_of_sub C' heq_C' hC'_sp
        · exact isDeltaSpecial_induce_of_sub C_u heq_Cu hC_sp
      · intro j
        cases j
        · exact not_inCycle_induce_of_sub C' ⟨x, hx_in_C'⟩ heq_C' hx_nC_C'
        · exact not_inCycle_induce_of_sub C_u ⟨x, hx_in⟩ heq_Cu hx_nC
    exact hNotSp hSp_G

/-- **Claim 1** (`clm:degree1`): If `G` is connected, not `Δ`-special, and has a vertex `v` of degree `≥ 2`
with `deg1Count G v = 0`, then `(cA Δ + cB Δ) * i(G) ≤ cA Δ * |V|`. -/
theorem claim_degree1 {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (hΔ : 4 ≤ Δ)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ w : V, G.degree w ≤ Δ)
    (hNotSp : ¬ IsDeltaSpecial Δ G)
    (v : V) (hv2 : 2 ≤ G.degree v) (hv_deg1 : deg1Count G v = 0)
    (hIH : ∀ H : SimpleGraph V, [DecidableRel H.Adj] →
      H.edgeFinset.card < G.edgeFinset.card →
      (∀ w : V, H.degree w ≤ Δ) →
      (cA Δ + cB Δ) * H.indepDominationNumber ≤ cA Δ * Fintype.card V + cB Δ * numSpecialComp Δ H) :
    (cA Δ + cB Δ) * G.indepDominationNumber ≤ cA Δ * Fintype.card V := by
  have hdeg_all : ∀ w : V, G.Adj v w → 2 ≤ G.degree w := fun w hvw => by
    have hpos : 0 < G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G w v).mpr hvw.symm⟩
    have hne1 : G.degree w ≠ 1 := fun hw1 => by
      have hmem : w ∈ (G.neighborFinset v).filter fun z => G.degree z = 1 :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v w).mpr hvw, hw1⟩
      have hpos1 : 0 < deg1Count G v := Finset.card_pos.mpr ⟨w, hmem⟩
      omega
    omega
  let H_of : V → SimpleGraph V := fun u => starDelGraph G v u
  have hH_lt : ∀ u : V, G.Adj v u → (H_of u).edgeFinset.card < G.edgeFinset.card := fun u _ => by
    have hex_ne : 1 < (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv2
    obtain ⟨z, hz_mem, hzu⟩ := Finset.exists_mem_ne hex_ne u
    rw [SimpleGraph.mem_neighborFinset] at hz_mem
    exact card_edgeFinset_starDelGraph_lt G hz_mem hzu
  have hiso_H : ∀ u : V, G.Adj v u → isoCount (H_of u) = 0 := fun u hvu => by
    rw [isoCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hd0
    by_cases hwv : w = v
    · have hpos : 0 < ((H_of u).neighborFinset v).card :=
        Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset (H_of u) v u).mpr ⟨hvu, by tauto⟩⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hpos
      rw [hwv] at hd0
      omega
    · by_cases hvw : G.Adj v w
      · have h2 := hdeg_all w hvw
        have hsub : G.neighborFinset w ⊆ insert v ((H_of u).neighborFinset w) := fun y hy => by
          by_cases hyv : y = v
          · exact Finset.mem_insert.mpr (Or.inl hyv)
          · rw [SimpleGraph.mem_neighborFinset] at hy
            refine Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset (H_of u) w y).mpr
              ⟨hy, by
                rintro (⟨h1, _⟩ | ⟨h2, _⟩)
                · exact hwv h1
                · exact hyv h2⟩)
        have hc := Finset.card_le_card hsub
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
        have := Finset.card_insert_le v ((H_of u).neighborFinset w)
        rw [SimpleGraph.card_neighborFinset_eq_degree, hd0] at this
        omega
      · have heq : (H_of u).degree w = G.degree w := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
          congr 1; ext y; simp only [SimpleGraph.mem_neighborFinset]
          exact ⟨fun h => h.1, fun h => ⟨h, by
            rintro (⟨h1, _⟩ | ⟨h2, _⟩)
            · exact hwv h1
            · exact hvw (h2 ▸ h.symm)⟩⟩
        have hpos_G : 0 < G.degree w := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          obtain ⟨p⟩ := hConn.preconnected w v
          cases p with
          | nil => exact (hwv rfl).elim
          | @cons _ z _ hwz _ =>
            exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset G w z).mpr hwz⟩
        omega
  open Classical in
  by_cases hex0 : ∃ u : V, G.Adj v u ∧ numSpecialComp Δ (H_of u) = 0
  · obtain ⟨u, hvu, hsp0⟩ := hex0
    have hi_le := indepDominationNumber_le_starDel G hvu
    have hIH' := hIH (H_of u) (hH_lt u hvu) (fun w => le_trans (degree_starDelGraph_le G v u w) (hMax w))
    rw [hsp0, Nat.mul_zero, add_zero] at hIH'
    exact le_trans (Nat.mul_le_mul_left _ hi_le) hIH'
  · push Not at hex0
    have hHasSp : ∀ u : V, G.Adj v u →
        ∃ c : (H_of u).ConnectedComponent,
          2 ≤ (compVerts (H_of u) c).card ∧
          IsDeltaSpecial Δ ((H_of u).induce (compVerts (H_of u) c : Set V)) := fun u hvu => by
      have hpos : isoCount (H_of u) < numSpecialComp Δ (H_of u) := by
        rw [hiso_H u hvu]; exact Nat.pos_of_ne_zero (hex0 u hvu)
      exact exists_nontrivial_special_comp_of_iso_lt (H_of u) hpos
    open Classical in
    by_cases hCaseA : ∃ (u : V) (_ : G.Adj v u) (c : (H_of u).ConnectedComponent),
        2 ≤ (compVerts (H_of u) c).card ∧
        IsDeltaSpecial Δ ((H_of u).induce (compVerts (H_of u) c : Set V)) ∧
        ∃ x : V, x ≠ u ∧ G.Adj v x ∧ x ∈ compVerts (H_of u) c
    · obtain ⟨u, _, c, hge2, hSp, x, hxu, hvx, hx_in⟩ := hCaseA
      exact claim1_subbranch_a hΔ G hConn hMax hNotSp v u x hvx hxu hIH c hSp hge2 hx_in
    · exfalso
      let C_blk : (u : G.neighborFinset v) → Finset V := fun u =>
        compVerts (H_of u.1) ((H_of u.1).connectedComponentMk v)
      have hC_prop : ∀ u : G.neighborFinset v,
          IsDeltaSpecial Δ ((H_of u.1).induce (C_blk u : Set V)) ∧
          (∀ x : V, x ≠ u.1 → G.Adj v x → x ∉ C_blk u) := fun u => by
        have hvu : G.Adj v u.1 := (SimpleGraph.mem_neighborFinset G v u.1).mp u.2
        obtain ⟨c, hge2, hSp⟩ := hHasSp u.1 hvu
        have hno_x : ∀ x : V, x ≠ u.1 → G.Adj v x → x ∉ compVerts (H_of u.1) c :=
          fun x hxu hvx hxin => hCaseA ⟨u.1, hvu, c, hge2, hSp, x, hxu, hvx, hxin⟩
        have hne_univ : compVerts (H_of u.1) c ≠ Finset.univ := fun heq => by
          have hex_ne : 1 < (G.neighborFinset v).card := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv2
          obtain ⟨z, hz_mem, hzu⟩ := Finset.exists_mem_ne hex_ne u.1
          rw [SimpleGraph.mem_neighborFinset] at hz_mem
          exact hno_x z hzu hz_mem (heq ▸ Finset.mem_univ z)
        have hv_in_c : v ∈ compVerts (H_of u.1) c := by
          obtain ⟨w₀, hw0⟩ := (by
            obtain ⟨a, ha⟩ := c.exists_rep
            exact ⟨a, mem_compVerts.mpr ha⟩ : (compVerts (H_of u.1) c).Nonempty)
          obtain ⟨w₁, hw1⟩ : ∃ w₁ : V, w₁ ∉ compVerts (H_of u.1) c := by
            by_contra hall; push Not at hall
            exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
          obtain ⟨p⟩ := hConn.preconnected w₀ w₁
          have find_cross : ∀ {a b : V} (q : G.Walk a b),
              a ∈ compVerts (H_of u.1) c → b ∉ compVerts (H_of u.1) c →
              ∃ y₁ ∈ compVerts (H_of u.1) c, ∃ y₂ ∉ compVerts (H_of u.1) c, G.Adj y₁ y₂ := by
            intro a b q
            induction q with
            | nil => intro ha hb; exact (hb ha).elim
            | @cons s t _ hst _ ih =>
              intro hs hb
              by_cases ht : t ∈ compVerts (H_of u.1) c
              · exact ih ht hb
              · exact ⟨s, hs, t, ht, hst⟩
          obtain ⟨y₁, hy1, y₂, hy2, hy12⟩ := find_cross p hw0 hw1
          have hcut : (y₁ = v ∧ y₂ ≠ u.1) ∨ (y₂ = v ∧ y₁ ≠ u.1) := by
            by_contra hok
            exact hy2 (mem_compVerts.mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj
              (show (H_of u.1).Adj y₁ y₂ from ⟨hy12, hok⟩)).symm.trans (mem_compVerts.mp hy1)))
          rcases hcut with ⟨rfl, _⟩ | ⟨rfl, hy1_nu⟩
          · exact hy1
          · exact (hno_x y₁ hy1_nu hy12.symm hy1).elim
        have hc_eq : (H_of u.1).connectedComponentMk v = c := mem_compVerts.mp hv_in_c
        rw [← hc_eq] at hSp hno_x
        exact ⟨hSp, hno_x⟩
      have hcover : ∀ w : V, w ≠ v → ∃ u : G.neighborFinset v, w ∈ C_blk u := fun w hwv => by
        obtain ⟨p_raw⟩ := hConn.preconnected v w
        let p := p_raw.toPath
        have step : ∀ {a : V} (q : G.Walk a w), q.IsPath → a = v → w ≠ v →
            ∃ u : G.neighborFinset v, w ∈ C_blk u := by
          intro a q hq ha hne
          cases q with
          | nil => exact (hne ha).elim
          | @cons _ u₀ _ hau r =>
            have hvu0 : G.Adj v u₀ := ha ▸ hau
            have hnd := hq.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd
            have hv_notin : v ∉ r.support := ha ▸ hnd.1
            have lift_H : ∀ {c d : V} (r₀ : G.Walk c d), v ∉ r₀.support → (H_of u₀).Reachable c d := by
              intro c d r₀
              induction r₀ with
              | nil => intro _; exact Reachable.refl _
              | @cons s t _ hst _ ih =>
                intro hmem
                rw [Walk.support_cons, List.mem_cons, not_or] at hmem
                have hsv : s ≠ v := fun h => hmem.1 h.symm
                have htv : t ≠ v := fun h => hmem.2 (h ▸ Walk.start_mem_support _)
                have hadj : (H_of u₀).Adj s t := ⟨hst, by
                  rintro (⟨h1, _⟩ | ⟨h2, _⟩)
                  · exact hsv h1
                  · exact htv h2⟩
                exact hadj.reachable.trans (ih hmem.2)
            have hvu0_H : (H_of u₀).Adj v u₀ := ⟨hvu0, by
              rintro (⟨_, h2⟩ | ⟨h1, _⟩)
              · exact h2 rfl
              · exact (G.ne_of_adj hvu0) h1.symm⟩
            refine ⟨⟨u₀, (SimpleGraph.mem_neighborFinset G v u₀).mpr hvu0⟩, mem_compVerts.mpr ?_⟩
            exact (ConnectedComponent.eq.mpr (hvu0_H.reachable.trans (lift_H r hv_notin))).symm
        exact step p.1 p.property rfl hwv
      have hdisj : ∀ u₁ u₂ : G.neighborFinset v, u₁ ≠ u₂ → ∀ w : V, w ≠ v →
          w ∈ C_blk u₁ → w ∉ C_blk u₂ := fun u₁ u₂ hne w hwv hw1 hw2 => by
        have reach_u_avoid : ∀ u : G.neighborFinset v, w ∈ C_blk u →
            (G.induce {y : V | y ≠ v}).Reachable ⟨w, hwv⟩
              ⟨u.1, ((SimpleGraph.mem_neighborFinset G v u.1).mp u.2).ne'⟩ := fun u hw_u => by
          obtain ⟨q_raw⟩ := ConnectedComponent.exact (mem_compVerts.mp hw_u)
          let q := q_raw.toPath
          have hwalk_u : ∀ {a b : V} (r : (H_of u.1).Walk a b),
              r.IsPath → ∀ (ha : a ≠ v), b = v →
              (G.induce {y : V | y ≠ v}).Reachable ⟨a, ha⟩
                ⟨u.1, ((SimpleGraph.mem_neighborFinset G v u.1).mp u.2).ne'⟩ := by
            intro a b r
            induction r with
            | nil => intro _ ha hb; exact (ha hb).elim
            | @cons s t _ hst _ ih =>
              intro hr hs ht
              by_cases htv : t = v
              · subst htv
                have hsu : s = u.1 := by
                  by_contra hsu
                  exact hst.2 (Or.inr ⟨rfl, hsu⟩)
                subst hsu
                exact Reachable.refl _
              · have hs_av : (G.induce {y : V | y ≠ v}).Adj ⟨s, hs⟩ ⟨t, htv⟩ := hst.1
                exact hs_av.reachable.trans (ih hr.of_cons htv ht)
          exact hwalk_u q.1 q.property hwv rfl
        have hr1 := reach_u_avoid u₁ hw1
        have hr2 := reach_u_avoid u₂ hw2
        have h12 : (G.induce {y : V | y ≠ v}).Reachable
            ⟨u₁.1, ((SimpleGraph.mem_neighborFinset G v u₁.1).mp u₁.2).ne'⟩
            ⟨u₂.1, ((SimpleGraph.mem_neighborFinset G v u₂.1).mp u₂.2).ne'⟩ := hr1.symm.trans hr2
        obtain ⟨q⟩ := h12
        have lift_H1 : ∀ {a b : {y : V | y ≠ v}} (r : (G.induce {y : V | y ≠ v}).Walk a b),
            (H_of u₁.1).Reachable a.1 b.1 := by
          intro a b r
          induction r with
          | nil => exact Reachable.refl _
          | @cons s t _ hst _ ih =>
            have hadj : (H_of u₁.1).Adj s.1 t.1 := ⟨hst, by
              rintro (⟨h1, _⟩ | ⟨h2, _⟩)
              · exact s.2 h1
              · exact t.2 h2⟩
            exact hadj.reachable.trans ih
        have hvu1 : G.Adj v u₁.1 := (SimpleGraph.mem_neighborFinset G v u₁.1).mp u₁.2
        have hvu1_H : (H_of u₁.1).Adj v u₁.1 := ⟨hvu1, by
          rintro (⟨_, h2⟩ | ⟨h1, _⟩)
          · exact h2 rfl
          · exact (G.ne_of_adj hvu1) h1.symm⟩
        have hu2_in_C1 : u₂.1 ∈ C_blk u₁ := mem_compVerts.mpr
          ((ConnectedComponent.eq.mpr (hvu1_H.reachable.trans (lift_H1 q))).symm)
        have hvu2 : G.Adj v u₂.1 := (SimpleGraph.mem_neighborFinset G v u₂.1).mp u₂.2
        exact (hC_prop u₁).2 u₂.1 (fun h => hne (Subtype.ext h.symm)) hvu2 hu2_in_C1
      have hclosed : ∀ u : G.neighborFinset v, ∀ a ∈ (C_blk u : Set V), a ≠ v →
          ∀ b : V, G.Adj a b → b ∈ (C_blk u : Set V) := by
        intro u a ha hav b hab
        have hadj_Hu : (H_of u.1).Adj a b := ⟨hab, by
          rintro (⟨h1, _⟩ | ⟨rfl, hbu⟩)
          · exact hav h1
          · exact (hC_prop u).2 a hbu hab.symm ha⟩
        exact mem_compVerts.mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj_Hu).symm.trans
          (mem_compVerts.mp ha))
      have heq_blk : ∀ u : G.neighborFinset v,
          ∀ a ∈ C_blk u, ∀ b ∈ C_blk u, (H_of u.1).Adj a b ↔ G.Adj a b := fun u a ha b hb =>
        ⟨fun h => h.1, fun h => ⟨h, by
          rintro (⟨rfl, hbu⟩ | ⟨rfl, hau⟩)
          · exact (hC_prop u).2 b hbu h hb
          · exact (hC_prop u).2 a hau h.symm ha⟩⟩
      have hSp_G : IsDeltaSpecial Δ G := by
        refine isDeltaSpecial_of_star_blocks G hConn v C_blk
          (fun u => mem_compVerts.mpr rfl) hcover hdisj hclosed ?_ ?_
        · intro u
          exact isDeltaSpecial_induce_of_sub (C_blk u) (heq_blk u) (hC_prop u).1
        · intro u
          have hdeg_le1 : ((H_of u.1).induce (C_blk u : Set V)).degree
              ⟨v, mem_compVerts.mpr rfl⟩ ≤ 1 := by
            refine le_trans (degree_induce_le (H_of u.1) (C_blk u) _) ?_
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub : (H_of u.1).neighborFinset v ⊆ ({u.1} : Finset V) := fun y hy => by
              rw [SimpleGraph.mem_neighborFinset] at hy
              rw [Finset.mem_singleton]
              by_contra hyu
              exact hy.2 (Or.inl ⟨rfl, hyu⟩)
            exact le_trans (Finset.card_le_card hsub) (Finset.card_singleton u.1).le
          exact not_inCycle_induce_of_sub (C_blk u) ⟨v, mem_compVerts.mpr rfl⟩ (heq_blk u) fun hc => by
            have := two_le_degree_of_inCycle _ hc; omega
      exact hNotSp hSp_G

end ClaimOne

end IndepDomination
