module

public import IndepDomination.ClaimOne

@[expose] public section

namespace IndepDomination

open SimpleGraph Finset

section SpecialStructure

/-- Every vertex in a finite connected `2`-regular graph belongs to a cycle (`InCycle`). -/
lemma inCycle_of_two_regular_connected {V : Type*} [Fintype V] [DecidableEq V]
    (C : SimpleGraph V) [DecidableRel C.Adj]
    (hConn : C.Connected) (hReg : ∀ v : V, C.degree v = 2) (v : V) :
    InCycle C v := by
  classical
  have hpos : 0 < (C.neighborFinset v).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hReg v]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  rw [SimpleGraph.mem_neighborFinset] at hu
  by_contra hno
  let C' := C.deleteEdges ({s(v, u)} : Set (Sym2 V))
  have hnotreach : ¬ C'.Reachable v u := fun hr => hno ⟨u, hu, hr⟩
  let S : Finset V := Finset.univ.filter fun x => C'.Reachable v x
  let GC := C'.induce (S : Set V)
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
  have hdeg_v : GC.degree ⟨v, hvS⟩ = 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : GC.neighborFinset ⟨v, hvS⟩ =
        ((C.neighborFinset v).erase u).attach.map
          ⟨fun z => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (show C'.Adj v z.1 from ⟨(SimpleGraph.mem_neighborFinset C v z.1).mp
              (Finset.mem_erase.mp z.2).2, fun he => by
              rw [SimpleGraph.fromEdgeSet_adj _, Set.mem_singleton_iff, Sym2.eq_iff] at he
              rcases he.1 with ⟨_, hzu⟩ | ⟨hvu, _⟩
              · exact (Finset.mem_erase.mp z.2).1 hzu
              · exact (C.ne_of_adj hu) hvu⟩).reachable⟩⟩,
            fun a b h => Subtype.ext (Subtype.mk.inj h)⟩ := by
      ext z
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
      constructor
      · intro hzv
        have hne_zu : z.1 ≠ u := fun hzu => by
          apply hzv.2
          exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨hzu ▸ Set.mem_singleton _, hzv.1.ne⟩
        exact ⟨⟨z.1, Finset.mem_erase.mpr ⟨hne_zu, (SimpleGraph.mem_neighborFinset C v z.1).mpr hzv.1⟩⟩,
          Finset.mem_attach _ _, Subtype.ext rfl⟩
      · rintro ⟨w, _, rfl⟩
        exact ⟨(SimpleGraph.mem_neighborFinset C v w.1).mp (Finset.mem_erase.mp w.2).2,
          fun he => by
            rw [SimpleGraph.fromEdgeSet_adj _, Set.mem_singleton_iff, Sym2.eq_iff] at he
            rcases he.1 with ⟨_, hwu⟩ | ⟨hvw, _⟩
            · exact (Finset.mem_erase.mp w.2).1 hwu
            · exact C.ne_of_adj hu hvw⟩
    rw [hsub, Finset.card_map, Finset.card_attach, Finset.card_erase_of_mem
      ((SimpleGraph.mem_neighborFinset C v u).mpr hu), SimpleGraph.card_neighborFinset_eq_degree, hReg v]
  have hdeg_other : ∀ x : (S : Set V), x.1 ≠ v → GC.degree x = 2 := fun x hx => by
    have hxu_ne : x.1 ≠ u := fun hxu => hnotreach (hxu ▸ (Finset.mem_filter.mp x.2).2)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hReg x.1, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ => y.1)
      (fun y hy => (SimpleGraph.mem_neighborFinset C x.1 y.1).mpr
        ((SimpleGraph.mem_neighborFinset GC x y).mp hy).1)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun y hy => by
        rw [SimpleGraph.mem_neighborFinset] at hy
        have hC' : C'.Adj x.1 y := ⟨hy, fun he => by
          rw [SimpleGraph.fromEdgeSet_adj _, Set.mem_singleton_iff, Sym2.eq_iff] at he
          rcases he.1 with ⟨hxv, _⟩ | ⟨hxu, _⟩
          · exact hx hxv
          · exact hxu_ne hxu⟩
        have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp x.2).2.trans hC'.reachable⟩
        exact ⟨⟨y, hyS⟩, (SimpleGraph.mem_neighborFinset GC x ⟨y, hyS⟩).mpr hC', rfl⟩)
  have hsum := GC.sum_degrees_eq_twice_card_edges
  have hsum_split : ∑ x : (S : Set V), GC.degree x =
      1 + ∑ _x ∈ (Finset.univ : Finset (S : Set V)).erase ⟨v, hvS⟩, 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨v, hvS⟩), hdeg_v]
    congr 1
    exact Finset.sum_congr rfl fun x hx => hdeg_other x fun heq =>
      (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
  rw [Finset.sum_const, smul_eq_mul] at hsum_split
  omega

/-- If every vertex in `Y = {w | 2 ≤ G.degree w}` has `deg1Count = d₁` with `d₁ ∈ {Δ/2, (Δ+1)/2}`
and `G[Y]` forms a clique `K_{Δ - d₁ + 1}`, then `G` is `Δ`-special. -/
lemma isDeltaSpecial_of_Y_clique {V : Type*} [Fintype V] [DecidableEq V]
    {Δ d₁ : ℕ} (hΔ : 4 ≤ Δ) (hd1_lt : d₁ < Δ)
    (hd1_mid : d₁ = (Δ + 1) / 2 ∨ d₁ = Δ / 2)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hExact : ∀ u : V, 2 ≤ G.degree u → deg1Count G u = d₁)
    (hex2 : ∃ v : V, 2 ≤ G.degree v)
    (hCard : Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) = Δ - d₁ + 1)
    (hClique : ∀ a b : ({w : V | 2 ≤ G.degree w} : Set V), a ≠ b →
      (G.induce ({w : V | 2 ≤ G.degree w} : Set V)).Adj a b) :
    IsDeltaSpecial Δ G := by
  classical
  have hge3 : 3 ≤ Δ - d₁ + 1 := by omega
  have hge2_Y : ∀ (v : V) (hv : 2 ≤ G.degree v),
      (G.induce ({w : V | 2 ≤ G.degree w} : Set V)).degree ⟨v, hv⟩ = Δ - d₁ := by
    intro v hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (G.induce ({w : V | 2 ≤ G.degree w} : Set V)).neighborFinset ⟨v, hv⟩ =
        Finset.univ.erase ⟨v, hv⟩ := by
      ext x
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      simp only [Finset.mem_univ, and_true]
      exact ⟨fun h => ((G.induce _).ne_of_adj h).symm, fun h => hClique _ _ (Ne.symm h)⟩
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hCard]
    omega
  have hall_Y_deg : ∀ v : V, 2 ≤ G.degree v → G.degree v = Δ := fun v hv => by
    have hpart := card_nbr_ge2_eq_degree_sub_deg1Count G hConn v hv
    have hd1 := hExact v hv
    have hge2_card : ((G.neighborFinset v).filter fun u => 2 ≤ G.degree u).card = Δ - d₁ := by
      rw [← hge2_Y v hv, ← SimpleGraph.card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij
        (fun x _ => x.1)
        (fun x hx => by
          rw [SimpleGraph.mem_neighborFinset] at hx
          exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v x.1).mpr hx, x.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => by
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
          exact ⟨⟨u, hu.2⟩,
            (SimpleGraph.mem_neighborFinset (G.induce ({w : V | 2 ≤ G.degree w} : Set V)) ⟨v, hv⟩ ⟨u, hu.2⟩).mpr hu.1,
            rfl⟩)
    omega
  have hInC_iff : ∀ v : V, InCycle G v ↔ 2 ≤ G.degree v := fun v => by
    constructor
    · exact fun hc => two_le_degree_of_inCycle G hc
    · intro hv
      have hcard3 : 3 ≤ Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) := by omega
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_ne (by
        rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset {w : V | 2 ≤ G.degree w}).card) ⟨v, hv⟩
      obtain ⟨b, hb1, hb2⟩ : ∃ b : {w : V | 2 ≤ G.degree w}, b ≠ ⟨v, hv⟩ ∧ b ≠ a := by
        have hne : ((Finset.univ.erase ⟨v, hv⟩).erase a).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          omega)
        obtain ⟨b, hb⟩ := hne
        rw [Finset.mem_erase, Finset.mem_erase] at hb
        exact ⟨b, hb.2.1, hb.1⟩
      exact inCycle_of_two_nbrs_reachable (hClique ⟨v, hv⟩ a ha.symm)
        (hClique ⟨v, hv⟩ b hb1.symm) (fun h => hb2 (Subtype.ext h.symm))
        (Adj.reachable (show (G.induce ({x : V | x ≠ v} : Set V)).Adj
          ⟨a.1, fun h => ha (Subtype.ext h)⟩ ⟨b.1, fun h => hb1 (Subtype.ext h)⟩ from
          hClique a b hb2.symm))
  refine ⟨hConn, fun v hv => hall_Y_deg v ((hInC_iff v).mp hv), ?_, ?_⟩
  · intro u v huv
    rcases adj_deg_ge_two_of_connected G hConn hex2 huv with hu | hv
    · exact Or.inl ((hInC_iff u).mpr hu)
    · exact Or.inr ((hInC_iff v).mpr hv)
  · intro c
    set C : Finset V := Finset.univ.filter fun v =>
      ∃ hv : InCycle G v, (G.induce {v : V | InCycle G v}).connectedComponentMk ⟨v, hv⟩ = c
    obtain ⟨v₀, hv0⟩ := c.exists_rep
    have hC_eq : C = Finset.univ.filter fun v => 2 ≤ G.degree v := by
      ext v
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv, _⟩; exact (hInC_iff v).mp hv
      · intro hv
        refine ⟨(hInC_iff v).mpr hv, ?_⟩
        rw [← hv0]
        by_cases heq : v = v₀.1
        · exact congrArg (G.induce {w : V | InCycle G w}).connectedComponentMk (Subtype.ext heq)
        · have hadj : (G.induce {w : V | InCycle G w}).Adj ⟨v, (hInC_iff v).mpr hv⟩ v₀ :=
            hClique ⟨v, hv⟩ ⟨v₀.1, (hInC_iff v₀.1).mp v₀.2⟩ (fun h => heq (congrArg Subtype.val h))
          exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    have hC_card : C.card = Δ - d₁ + 1 := by
      rw [hC_eq, ← Fintype.card_subtype]
      exact hCard
    have hC_cl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b := fun a ha b hb hab => by
      rw [hC_eq] at ha hb
      rw [Finset.mem_filter] at ha hb
      exact hClique ⟨a, ha.2⟩ ⟨b, hb.2⟩ (fun h => hab (congrArg Subtype.val h))
    rcases hd1_mid with hd1_eq | hd1_eq
    · right; left; exact ⟨by omega, hC_cl⟩
    · left; exact ⟨by omega, hC_cl⟩

/-- When `G[Y]` is an odd `2`-regular cycle (`Δ - d₁ = 2`, every `Y`-vertex has degree `Δ`),
if either `Δ = 4` or `Δ = 5 ∧ d₁ = 3 ∧ |Y| = 3`, then `G` is `Δ`-special. -/
lemma isDeltaSpecial_of_oddCycle_four_or_tri {V : Type*} [Fintype V] [DecidableEq V]
    {Δ d₁ : ℕ} (hΔ : 4 ≤ Δ) (hd1_lt : d₁ < Δ) (hDiff2 : Δ - d₁ = 2)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hExact : ∀ u : V, 2 ≤ G.degree u → deg1Count G u = d₁)
    (hReg : ∀ a : ({w : V | 2 ≤ G.degree w} : Set V),
      (G.induce ({w : V | 2 ≤ G.degree w} : Set V)).degree a = 2)
    (hOdd : Odd (Fintype.card ({w : V | 2 ≤ G.degree w} : Set V)))
    (hCase : Δ = 4 ∨ (Δ = 5 ∧ d₁ = 3 ∧ Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) = 3)) :
    IsDeltaSpecial Δ G := by
  classical
  have hex2 : ∃ w : V, 2 ≤ G.degree w := by
    have hpos : 0 < Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) := Nat.pos_of_ne_zero fun h0 =>
      Nat.not_odd_zero (h0 ▸ hOdd)
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨w.1, w.2⟩
  have hY_conn := connected_induce_deg_ge_two G hConn hex2
  have hInC_Y : ∀ v : V, 2 ≤ G.degree v → InCycle G v := fun v hv => by
    have hic := inCycle_of_two_regular_connected (G.induce {w : V | 2 ≤ G.degree w}) hY_conn hReg ⟨v, hv⟩
    obtain ⟨w, hvw, ⟨q⟩⟩ := hic
    exact ⟨w.1, hvw, ⟨q.map
      { toFun := Subtype.val
        map_rel' := fun {a b} hab => by
          rw [SimpleGraph.deleteEdges_adj] at hab ⊢
          exact ⟨hab.1, fun he => hab.2 (by
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at he ⊢
            rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
            · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)⟩ }⟩⟩
  have hInC_iff : ∀ v : V, InCycle G v ↔ 2 ≤ G.degree v :=
    fun v => ⟨two_le_degree_of_inCycle G, hInC_Y v⟩
  have hall_Y_deg : ∀ v : V, 2 ≤ G.degree v → G.degree v = Δ := fun v hv => by
    have hpart := card_nbr_ge2_eq_degree_sub_deg1Count G hConn v hv
    have hd1 := hExact v hv
    have hge2_card : ((G.neighborFinset v).filter fun u => 2 ≤ G.degree u).card = 2 := by
      conv_rhs => rw [← hReg ⟨v, hv⟩, ← SimpleGraph.card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij
        (fun x _ => x.1)
        (fun x hx => by
          rw [SimpleGraph.mem_neighborFinset] at hx
          exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G v x.1).mpr hx, x.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => by
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
          exact ⟨⟨u, hu.2⟩,
            (SimpleGraph.mem_neighborFinset (G.induce ({w : V | 2 ≤ G.degree w} : Set V)) ⟨v, hv⟩ ⟨u, hu.2⟩).mpr hu.1,
            rfl⟩)
    omega
  refine ⟨hConn, fun v hv => hall_Y_deg v ((hInC_iff v).mp hv), ?_, ?_⟩
  · intro u v huv
    rcases adj_deg_ge_two_of_connected G hConn hex2 huv with hu | hv
    · exact Or.inl ((hInC_iff u).mpr hu)
    · exact Or.inr ((hInC_iff v).mpr hv)
  · intro c
    set C : Finset V := Finset.univ.filter fun v =>
      ∃ hv : InCycle G v, (G.induce {v : V | InCycle G v}).connectedComponentMk ⟨v, hv⟩ = c
    obtain ⟨v₀, hv0⟩ := c.exists_rep
    have hC_eq : C = Finset.univ.filter fun v => 2 ≤ G.degree v := by
      ext v
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hv, _⟩; exact (hInC_iff v).mp hv
      · intro hv
        refine ⟨(hInC_iff v).mpr hv, ?_⟩
        rw [← hv0]
        obtain ⟨q⟩ := hY_conn.preconnected ⟨v, hv⟩ ⟨v₀.1, (hInC_iff v₀.1).mp v₀.2⟩
        let hom : G.induce {w : V | 2 ≤ G.degree w} →g G.induce {w : V | InCycle G w} :=
          { toFun := fun z => ⟨z.1, (hInC_iff z.1).mpr z.2⟩
            map_rel' := fun h => h }
        exact ConnectedComponent.eq.mpr ⟨q.map hom⟩
    have hC_card : C.card = Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) := by
      rw [hC_eq]
      exact (Fintype.card_subtype (fun w : V => 2 ≤ G.degree w)).symm
    have hY3 : 3 ≤ Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) := by
      obtain ⟨w, hw⟩ := hex2
      have := hReg ⟨w, hw⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
      have hc := Finset.card_le_card
        (Finset.subset_univ (insert ⟨w, hw⟩ ((G.induce {w : V | 2 ≤ G.degree w}).neighborFinset ⟨w, hw⟩)))
      rw [Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self _ _), this,
        Finset.card_univ] at hc
      exact hc
    rcases hCase with rfl | ⟨rfl, rfl, hCard3⟩
    · right; right
      refine ⟨rfl, hC_card ▸ hOdd, hC_card ▸ hY3, fun a ha => ?_⟩
      rw [hC_eq, Finset.mem_filter] at ha
      have hr := hReg ⟨a, ha.2⟩
      conv_rhs => rw [← hr, ← SimpleGraph.card_neighborFinset_eq_degree]
      symm
      refine Finset.card_bij
        (fun x _ => x.1)
        (fun x hx => by
          rw [SimpleGraph.mem_neighborFinset] at hx
          exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G a x.1).mpr hx,
            (hInC_iff x.1).mpr x.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun u hu => by
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
          exact ⟨⟨u, (hInC_iff u).mp hu.2⟩,
            (SimpleGraph.mem_neighborFinset (G.induce {w : V | 2 ≤ G.degree w}) ⟨a, ha.2⟩ ⟨u, (hInC_iff u).mp hu.2⟩).mpr hu.1,
            rfl⟩)
    · right; left
      refine ⟨by omega, fun a ha b hb hab => ?_⟩
      rw [hC_eq, Finset.mem_filter] at ha hb
      by_contra hnab
      have hsub_a : (G.induce {w : V | 2 ≤ G.degree w}).neighborFinset ⟨a, ha.2⟩ ⊆
          (Finset.univ.erase ⟨a, ha.2⟩).erase ⟨b, hb.2⟩ := fun z hz => by
        rw [SimpleGraph.mem_neighborFinset] at hz
        refine Finset.mem_erase.mpr ⟨fun hzb => by subst hzb; exact hnab hz,
          Finset.mem_erase.mpr ⟨((G.induce _).ne_of_adj hz).symm, Finset.mem_univ _⟩⟩
      have hc := Finset.card_le_card hsub_a
      rw [SimpleGraph.card_neighborFinset_eq_degree, hReg ⟨a, ha.2⟩,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hab (congrArg Subtype.val h.symm),
          Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hCard3] at hc
      omega

/-- Independent domination bound for the remaining `Δ = 5, d₁ = 3` odd-cycle case with `|Y| ≥ 5`. -/
lemma indepDom_le_oddCycle_five_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected)
    (hExact : ∀ u : V, 2 ≤ G.degree u → deg1Count G u = 3)
    (hReg : ∀ a : ({w : V | 2 ≤ G.degree w} : Set V),
      (G.induce ({w : V | 2 ≤ G.degree w} : Set V)).degree a = 2)
    (hOdd : Odd (Fintype.card ({w : V | 2 ≤ G.degree w} : Set V)))
    (hGe5 : 5 ≤ Fintype.card ({w : V | 2 ≤ G.degree w} : Set V)) :
    9 * G.indepDominationNumber ≤ 5 * Fintype.card V := by
  classical
  let Y : Finset V := Finset.univ.filter fun w => 2 ≤ G.degree w
  let X : Finset V := Finset.univ.filter fun w => ¬ 2 ≤ G.degree w
  have hex2 : ∃ w : V, 2 ≤ G.degree w := by
    have hpos : 0 < Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) := by omega
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨w.1, w.2⟩
  have hY_conn := connected_induce_deg_ge_two G hConn hex2
  have hY_card : Y.card = Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) := by
    convert (Fintype.card_subtype (fun w : V => 2 ≤ G.degree w)).symm
  have hdisj : Disjoint Y X := Finset.disjoint_left.mpr fun w hw hwx =>
    (Finset.mem_filter.mp hwx).2 (Finset.mem_filter.mp hw).2
  have hunion : Y ∪ X = Finset.univ := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Y, X]; tauto
  have hX_deg1 : ∀ x ∈ X, G.degree x = 1 ∧ ∃ y ∈ Y, G.Adj x y := fun x hx => by
    have hle1 : G.degree x ≤ 1 := by
      have := (Finset.mem_filter.mp hx).2; omega
    have hpos : 0 < G.degree x := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      obtain ⟨y₀, hy₀⟩ := hex2
      have hne : x ≠ y₀ := fun h => (Finset.mem_filter.mp hx).2 (h ▸ hy₀)
      obtain ⟨p⟩ := hConn.preconnected x y₀
      cases p with
      | nil => exact (hne rfl).elim
      | @cons _ z _ hxz _ =>
        exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset G x z).mpr hxz⟩
    have hdeg1 : G.degree x = 1 := by omega
    have hnb_pos : 0 < (G.neighborFinset x).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg1]; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hnb_pos
    rw [SimpleGraph.mem_neighborFinset] at hy
    have hy2 : 2 ≤ G.degree y := by
      rcases adj_deg_ge_two_of_connected G hConn hex2 hy with h1 | h2
      · omega
      · exact h2
    exact ⟨hdeg1, y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2⟩, hy⟩
  have hX_card : X.card = 3 * Y.card := by
    have hfib : ∀ y ∈ Y, (X.filter fun x => G.Adj x y).card = 3 := fun y hy => by
      have hy2 := (Finset.mem_filter.mp hy).2
      have heq_deg : X.filter (fun x => G.Adj x y) =
          (G.neighborFinset y).filter (fun x => G.degree x = 1) := by
        ext x
        simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hxX, hxy⟩ => ⟨hxy.symm, (hX_deg1 x hxX).1⟩,
          fun ⟨hyx, hx1⟩ => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hyx.symm⟩⟩
      rw [heq_deg]
      exact hExact y hy2
    have hX_eq : X = Y.biUnion (fun y => X.filter fun x => G.Adj x y) := by
      ext x
      rw [Finset.mem_biUnion]
      constructor
      · intro hx
        obtain ⟨_, y, hyY, hxy⟩ := hX_deg1 x hx
        exact ⟨y, hyY, Finset.mem_filter.mpr ⟨hx, hxy⟩⟩
      · rintro ⟨y, _, hx⟩
        exact (Finset.mem_filter.mp hx).1
    have hX_part : X.card = ∑ y ∈ Y, (X.filter fun x => G.Adj x y).card := by
      conv_lhs => rw [hX_eq]
      rw [Finset.card_biUnion]
      intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact hne (eq_of_degree_eq_one_adj (hX_deg1 x hx1.1).1 hx1.2 hx2.2)
    rw [hX_part, Finset.sum_congr rfl fun y hy => hfib y hy, Finset.sum_const, smul_eq_mul, mul_comm]
  have hV_card : Fintype.card V = 4 * Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) := by
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, hX_card, hY_card] at hsum
    omega
  obtain ⟨w₀⟩ : Nonempty {w : V | 2 ≤ G.degree w} := ⟨⟨hex2.choose, hex2.choose_spec⟩⟩
  obtain ⟨_, S, hS_dom, _, _, _, hS_indep, hS_card⟩ :=
    card_colorClass_eq_of_oddCycle_del (G.induce {w : V | 2 ≤ G.degree w})
      hY_conn hOdd (by omega) hReg w₀
  let SY : Finset V := S.image Subtype.val
  let SX : Finset V := X.filter fun x => ∃ y : {w : V | 2 ≤ G.degree w}, y ∉ S ∧ G.Adj x y.1
  let T : Finset V := SY ∪ SX
  have hSY_card : SY.card = S.card := Finset.card_image_of_injective _ Subtype.val_injective
  have hSX_card : SX.card = 3 * (Fintype.card {w : V | 2 ≤ G.degree w} - S.card) := by
    let Ycomp : Finset {w : V | 2 ≤ G.degree w} := Finset.univ \ S
    have hSX_eq : SX = Ycomp.biUnion (fun y => X.filter fun x => G.Adj x y.1) := by
      ext x
      rw [Finset.mem_biUnion]
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, SX, Ycomp]
      exact ⟨fun ⟨hx, y, hyS, hxy⟩ => ⟨y, hyS, hx, hxy⟩, fun ⟨y, hyS, hx, hxy⟩ => ⟨hx, y, hyS, hxy⟩⟩
    rw [hSX_eq, Finset.card_biUnion]
    · have hfib : ∀ y : {w : V | 2 ≤ G.degree w}, (X.filter fun x => G.Adj x y.1).card = 3 := fun y => by
        have heq_deg : X.filter (fun x => G.Adj x y.1) =
            (G.neighborFinset y.1).filter (fun x => G.degree x = 1) := by
          ext x
          simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨hxX, hxy⟩ => ⟨hxy.symm, (hX_deg1 x hxX).1⟩,
            fun ⟨hyx, hx1⟩ => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hyx.symm⟩⟩
        rw [heq_deg]
        exact hExact y.1 y.2
      rw [Finset.sum_congr rfl fun y _ => hfib y, Finset.sum_const, smul_eq_mul, mul_comm,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_filter] at hx1 hx2
      exact hne (Subtype.ext (eq_of_degree_eq_one_adj (hX_deg1 x hx1.1).1 hx1.2 hx2.2))
  have hdisj_T : Disjoint SY SX := Finset.disjoint_left.mpr fun w hw1 hw2 => by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hw1
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2 y.2
  have hT_indep : G.IsIndepSet (T : Set V) := by
    intro a ha b hb hab hadj
    rw [Finset.mem_coe, Finset.mem_union] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      exact hS_indep ha' hb' (fun h => hab (congrArg Subtype.val h)) hadj
    · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_filter] at hb
      obtain ⟨y, hyS, hby⟩ := hb.2
      have hya : y = a' := Subtype.ext (eq_of_degree_eq_one_adj (hX_deg1 b hb.1).1 hby hadj.symm)
      exact hyS (hya ▸ ha')
    · obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      rw [Finset.mem_filter] at ha
      obtain ⟨y, hyS, hay⟩ := ha.2
      have hyb : y = b' := Subtype.ext (eq_of_degree_eq_one_adj (hX_deg1 a ha.1).1 hay hadj)
      exact hyS (hyb ▸ hb')
    · rw [Finset.mem_filter] at ha hb
      have h2 := adj_deg_ge_two_of_connected G hConn hex2 hadj
      have := (Finset.mem_filter.mp ha.1).2
      have := (Finset.mem_filter.mp hb.1).2
      omega
  have hT_dom : ∀ v : V, v ∈ T ∨ ∃ w ∈ T, G.Adj v w := fun v => by
    by_cases hvY : 2 ≤ G.degree v
    · by_cases hvS : (⟨v, hvY⟩ : {w : V | 2 ≤ G.degree w}) ∈ S
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hvS, rfl⟩))
      · obtain ⟨y, hyS, hvy⟩ := hS_dom ⟨v, hvY⟩ hvS
        exact Or.inr ⟨y.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hyS, rfl⟩), hvy⟩
    · have hvX : v ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvY⟩
      obtain ⟨_, y, hyY, hvy⟩ := hX_deg1 v hvX
      have hy2 : 2 ≤ G.degree y := (Finset.mem_filter.mp hyY).2
      by_cases hyS : (⟨y, hy2⟩ : {w : V | 2 ≤ G.degree w}) ∈ S
      · exact Or.inr ⟨y, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hyS, rfl⟩), hvy⟩
      · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvX, ⟨y, hy2⟩, hyS, hvy⟩))
  have hi_le := indepDominationNumber_le_of_isIndepDominating G hT_indep hT_dom
  have hT_card : T.card = 2 * Fintype.card {w : V | 2 ≤ G.degree w} + 1 := by
    rw [Finset.card_union_of_disjoint hdisj_T, hSY_card, hSX_card]
    omega
  omega

end SpecialStructure

section MainTheoremProof

/-- Auxiliary strong induction proving **Theorem 4.1** (`arXiv:2202.09594`) over any finite graph `G`
with `4 ≤ Δ` and `∀ v, G.degree v ≤ Δ` bounded in size by `m ≥ |V| + |E|`. -/
private theorem thm_main_aux :
    ∀ (m : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V + G.edgeFinset.card ≤ m →
      ∀ {Δ : ℕ}, 4 ≤ Δ → (∀ v : V, G.degree v ≤ Δ) →
      (cA Δ + cB Δ) * G.indepDominationNumber ≤
        cA Δ * Fintype.card V + cB Δ * numSpecialComp Δ G := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m IH =>
    intro V _ _ G _ hm Δ hΔ hMax
    classical
    by_cases hEmpty : IsEmpty V
    · rw [indepDominationNumber_of_isEmpty G, Nat.mul_zero]; omega
    · rw [not_isEmpty_iff] at hEmpty
      by_cases hConn : G.Connected
      · by_cases hSp : IsDeltaSpecial Δ G
        · rw [numSpecialComp_eq_one_of_connected G hConn hSp, Nat.mul_one]
          have hprop := prop_special hΔ G hSp
          by_cases h5 : Δ = 5
          · subst h5
            simp only [cA, cB, ↓reduceIte]
            norm_num at hprop
            have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
            omega
          · rw [cA_eq_of_ne_five h5, cB_eq_of_ne_five h5, hprop]
        · rw [numSpecialComp_eq_zero_of_connected G hConn hSp, Nat.mul_zero, add_zero]
          by_cases hHasDeg1 : ∀ u : V, 2 ≤ G.degree u → 1 ≤ deg1Count G u
          · by_cases hex2 : ∃ v : V, 2 ≤ G.degree v
            · let Y : Finset V := Finset.univ.filter fun u => 2 ≤ G.degree u
              have hY_ne : Y.Nonempty := by
                obtain ⟨v₀, hv₀⟩ := hex2
                exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩
              let d₁ : ℕ := Y.sup fun u => deg1Count G u
              have hd1_le : ∀ u : V, 2 ≤ G.degree u → deg1Count G u ≤ d₁ := fun u hu =>
                Finset.le_sup (f := fun w => deg1Count G w)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
              obtain ⟨v₀, hv0_mem, hv0_eq⟩ := Finset.exists_mem_eq_sup Y hY_ne (fun u => deg1Count G u)
              have hv0_deg : 2 ≤ G.degree v₀ := (Finset.mem_filter.mp hv0_mem).2
              have hd1_ex : ∃ v : V, 2 ≤ G.degree v ∧ deg1Count G v = d₁ :=
                ⟨v₀, hv0_deg, hv0_eq.symm⟩
              have hd1_pos : 1 ≤ d₁ := by
                have := hHasDeg1 v₀ hv0_deg; omega
              have hd1_le_D : d₁ ≤ Δ := by
                have h1 : deg1Count G v₀ ≤ G.degree v₀ := by
                  rw [deg1Count, ← SimpleGraph.card_neighborFinset_eq_degree]
                  exact Finset.card_le_card (Finset.filter_subset _ _)
                have := hMax v₀
                omega
              by_cases hd1_eqD : d₁ = Δ
              · have hv0_eqD : G.degree v₀ = Δ := by
                  have h1 : deg1Count G v₀ ≤ G.degree v₀ := by
                    rw [deg1Count, ← SimpleGraph.card_neighborFinset_eq_degree]
                    exact Finset.card_le_card (Finset.filter_subset _ _)
                  have := hMax v₀
                  omega
                have hnb_deg1 : ∀ y : V, G.Adj v₀ y → G.degree y = 1 := fun y hvy => by
                  have heq : (G.neighborFinset v₀).filter (fun z => G.degree z = 1) =
                      G.neighborFinset v₀ := Finset.eq_of_subset_of_card_le
                    (Finset.filter_subset _ _) (by
                      rw [SimpleGraph.card_neighborFinset_eq_degree]; change G.degree v₀ ≤ deg1Count G v₀; omega)
                  have hy : y ∈ (G.neighborFinset v₀).filter (fun z => G.degree z = 1) := by
                    rw [heq, SimpleGraph.mem_neighborFinset]; exact hvy
                  exact (Finset.mem_filter.mp hy).2
                have hdom : ∀ x : V, x ∈ ({v₀} : Finset V) ∨ ∃ u ∈ ({v₀} : Finset V), G.Adj x u := by
                  intro x
                  obtain ⟨p⟩ := hConn.preconnected v₀ x
                  have walk_sub : ∀ {a b : V} (q : G.Walk a b), a = v₀ ∨ G.Adj v₀ a → b = v₀ ∨ G.Adj v₀ b := by
                    intro a b q
                    induction q with
                    | nil => exact id
                    | @cons s t _ hst _ ih =>
                      intro hs; apply ih
                      rcases hs with rfl | hvs
                      · exact Or.inr hst
                      · exact Or.inl (eq_of_degree_eq_one_adj (hnb_deg1 s hvs) hst hvs.symm)
                  rcases walk_sub p (Or.inl rfl) with rfl | hvx
                  · exact Or.inl (Finset.mem_singleton_self _)
                  · exact Or.inr ⟨v₀, Finset.mem_singleton_self _, hvx.symm⟩
                have hind : G.IsIndepSet (({v₀} : Finset V) : Set V) := fun _ ha _ hb hne => by
                  simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb
                  exact (hne (ha.trans hb.symm)).elim
                have hi_le1 : G.indepDominationNumber ≤ 1 :=
                  le_trans (indepDominationNumber_le_of_isIndepDominating G hind hdom)
                    (Finset.card_singleton v₀).le
                have hV_ge : Δ + 1 ≤ Fintype.card V := by
                  have hsub := Finset.subset_univ (insert v₀ (G.neighborFinset v₀))
                  have hc := Finset.card_le_card hsub
                  rw [Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self G v₀),
                    SimpleGraph.card_neighborFinset_eq_degree, hv0_eqD, Finset.card_univ] at hc
                  exact hc
                by_cases h5 : Δ = 5
                · subst h5; simp only [cA, cB, ↓reduceIte] at hi_le1 hV_ge ⊢; omega
                · rw [cA_eq_of_ne_five h5, cB_eq_of_ne_five h5]
                  have hD_le : Δ ≤ Δ ^ 2 / 4 := by
                    rw [Nat.le_div_iff_mul_le (by omega : 0 < 4)]; nlinarith
                  nlinarith
              · have hd1_lt : d₁ < Δ := by omega
                by_cases hless : ∃ u : V, 2 ≤ G.degree u ∧ deg1Count G u < d₁
                · obtain ⟨v, _, hsel⟩ := lemma_select hΔ G hConn hMax hex2 hHasDeg1 hd1_le hd1_ex hless
                  let R : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
                  have hlt_m : Fintype.card R + (G.induce R).edgeFinset.card < m := by
                    have hsub : (Finset.univ.filter fun u : V => u ≠ v ∧ ¬ G.Adj v u) ⊂ Finset.univ :=
                      Finset.ssubset_univ_iff.mpr (fun heq => by
                        have hv_mem : v ∈ Finset.univ.filter fun u : V => u ≠ v ∧ ¬ G.Adj v u :=
                          by rw [heq]; exact Finset.mem_univ v
                        exact (Finset.mem_filter.mp hv_mem).2.1 rfl)
                    have hcard_lt : Fintype.card R < Fintype.card V := by
                      rw [Fintype.card_subtype]
                      exact Finset.card_lt_card hsub
                    have hedges : (G.induce R).edgeFinset.card ≤ G.edgeFinset.card := by
                      classical
                      refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val)
                        (fun e he => by
                          rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
                          induction e using Sym2.ind with | _ a b =>
                            exact he)
                        (fun e₁ _ e₂ _ heq => Sym2.map.injective Subtype.val_injective heq)
                    omega
                  have hIH_R := IH _ hlt_m (G.induce R) le_rfl hΔ fun x => by
                    rw [← SimpleGraph.card_neighborFinset_eq_degree]
                    have h1 : ((G.induce R).neighborFinset x).card ≤ G.degree x.1 := by
                      rw [← SimpleGraph.card_neighborFinset_eq_degree]
                      exact Finset.card_le_card_of_injOn Subtype.val
                        (fun y hy => (SimpleGraph.mem_neighborFinset G x.1 y.1).mpr
                          ((SimpleGraph.mem_neighborFinset (G.induce R) x y).mp hy))
                        (fun _ _ _ _ h => Subtype.ext h)
                    exact le_trans h1 (hMax x.1)
                  have hSpec_R := numSpecialComp_complClosedNbr_eq_isoCount hΔ G hConn hMax hHasDeg1 v
                  exact main_step_via_complClosedNbr G v hIH_R hSpec_R (cB_iso_le_cA_deg hΔ hsel)
                · have hExact : ∀ u : V, 2 ≤ G.degree u → deg1Count G u = d₁ := fun u hu => by
                    have h1 := hd1_le u hu
                    have h2 : ¬ deg1Count G u < d₁ := fun h => hless ⟨u, hu, h⟩
                    omega
                  by_cases hCond : ∃ v : V, 2 ≤ G.degree v ∧
                      ((d₁ ≠ (Δ + 1) / 2 ∧ d₁ ≠ Δ / 2) ∨ G.degree v < Δ)
                  · obtain ⟨v, hv2, hcond_v⟩ := hCond
                    let R : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
                    have hlt_m : Fintype.card R + (G.induce R).edgeFinset.card < m := by
                      have hsub : (Finset.univ.filter fun u : V => u ≠ v ∧ ¬ G.Adj v u) ⊂ Finset.univ :=
                        Finset.ssubset_univ_iff.mpr (fun heq => by
                          have hv_mem : v ∈ Finset.univ.filter fun u : V => u ≠ v ∧ ¬ G.Adj v u :=
                            by rw [heq]; exact Finset.mem_univ v
                          exact (Finset.mem_filter.mp hv_mem).2.1 rfl)
                      have hcard_lt : Fintype.card R < Fintype.card V := by
                        rw [Fintype.card_subtype]; exact Finset.card_lt_card hsub
                      have hedges : (G.induce R).edgeFinset.card ≤ G.edgeFinset.card := by
                        classical
                        refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val)
                          (fun e he => by
                            rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he ⊢
                            induction e using Sym2.ind with | _ a b =>
                              exact he)
                          (fun e₁ _ e₂ _ heq => Sym2.map.injective Subtype.val_injective heq)
                      omega
                    have hIH_R := IH _ hlt_m (G.induce R) le_rfl hΔ fun x => by
                      rw [← SimpleGraph.card_neighborFinset_eq_degree]
                      have h1 : ((G.induce R).neighborFinset x).card ≤ G.degree x.1 := by
                        rw [← SimpleGraph.card_neighborFinset_eq_degree]
                        exact Finset.card_le_card_of_injOn Subtype.val
                          (fun y hy => (SimpleGraph.mem_neighborFinset G x.1 y.1).mpr
                            ((SimpleGraph.mem_neighborFinset (G.induce R) x y).mp hy))
                          (fun _ _ _ _ h => Subtype.ext h)
                      exact le_trans h1 (hMax x.1)
                    have hSpec_R := numSpecialComp_complClosedNbr_eq_isoCount hΔ G hConn hMax hHasDeg1 v
                    have hIso_R : cB Δ * (isoCount (G.induce R) + 1) ≤ cA Δ * G.degree v := by
                      by_cases hEx : Δ = 5 ∧ G.degree v = 4 ∧ d₁ = 2
                      · rcases hEx with ⟨rfl, hv4, hd2⟩
                        have hiso_eq := isoCount_complClosedNbr_eq_sum G hConn v hv2 hHasDeg1
                        have hpart := card_nbr_ge2_eq_degree_sub_deg1Count G hConn v hv2
                        rw [hExact v hv2, hv4, hd2] at hpart
                        let S_ge2 := (G.neighborFinset v).filter fun u => 2 ≤ G.degree u
                        have hS2 : S_ge2.card = 2 := by change S_ge2.card + 2 = 4 at hpart; omega
                        have hsum : ∑ y ∈ S_ge2, deg1Count G y = 4 := by
                          rw [Finset.sum_congr rfl fun y hy => by
                            rw [hExact y (Finset.mem_filter.mp hy).2, hd2],
                            Finset.sum_const, smul_eq_mul, hS2]
                        change isoCount (G.induce R) = ∑ y ∈ S_ge2, deg1Count G y at hiso_eq
                        rw [hiso_eq, hsum, hv4]
                        simp [cA, cB]
                      · exact cB_iso_le_cA_deg hΔ
                          (lemma_select2 hΔ hd1_pos G hConn hMax hExact v hv2 hcond_v hEx)
                    exact main_step_via_complClosedNbr G v hIH_R hSpec_R hIso_R
                  · push Not at hCond
                    have hmid : d₁ = (Δ + 1) / 2 ∨ d₁ = Δ / 2 := by
                      obtain ⟨v, hv⟩ := hex2
                      have := (hCond v hv).1
                      by_cases h1 : d₁ = (Δ + 1) / 2
                      · exact Or.inl h1
                      · exact Or.inr (this h1)
                    have hall_D : ∀ v : V, 2 ≤ G.degree v → G.degree v = Δ := fun v hv => by
                      have h1 := (hCond v hv).2
                      have h2 := hMax v
                      omega
                    have hNotK : ¬ (Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) = Δ - d₁ + 1 ∧
                        ∀ a b : ({w : V | 2 ≤ G.degree w} : Set V), a ≠ b →
                          (G.induce ({w : V | 2 ≤ G.degree w} : Set V)).Adj a b) := by
                      rintro ⟨hCard, hClique⟩
                      exact hSp (isDeltaSpecial_of_Y_clique hΔ hd1_lt hmid G hConn hExact hex2 hCard hClique)
                    by_cases hOddC : Δ - d₁ = 2 ∧ Odd (Fintype.card ({w : V | 2 ≤ G.degree w} : Set V)) ∧
                        ∀ a : ({w : V | 2 ≤ G.degree w} : Set V),
                          (G.induce ({w : V | 2 ≤ G.degree w} : Set V)).degree a = 2
                    · rcases hOddC with ⟨hDiff2, hOdd, hReg⟩
                      have hD45 : Δ = 4 ∨ (Δ = 5 ∧ d₁ = 3) := by omega
                      rcases hD45 with rfl | ⟨rfl, hd1_3⟩
                      · exact absurd (isDeltaSpecial_of_oddCycle_four_or_tri hΔ hd1_lt hDiff2 G hConn
                          hExact hReg hOdd (Or.inl rfl)) hSp
                      · have hY3 : 3 ≤ Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) := by
                          have hpos : 0 < Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) :=
                            Nat.pos_of_ne_zero fun h0 => Nat.not_odd_zero (h0 ▸ hOdd)
                          obtain ⟨w⟩ := Fintype.card_pos_iff.mp hpos
                          have := hReg w
                          rw [← SimpleGraph.card_neighborFinset_eq_degree] at this
                          have hc := Finset.card_le_card (Finset.subset_univ
                            (insert w ((G.induce {w : V | 2 ≤ G.degree w}).neighborFinset w)))
                          rw [Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self _ _),
                            this, Finset.card_univ] at hc
                          exact hc
                        by_cases hCard3 : Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) = 3
                        · exact absurd (isDeltaSpecial_of_oddCycle_four_or_tri hΔ hd1_lt hDiff2 G hConn
                            hExact hReg hOdd (Or.inr ⟨rfl, hd1_3, hCard3⟩)) hSp
                        · have hGe5 : 5 ≤ Fintype.card ({w : V | 2 ≤ G.degree w} : Set V) := by
                            rcases hOdd with ⟨k, hk⟩
                            omega
                          have hmain5 := indepDom_le_oddCycle_five_three G hConn
                            (fun u hu => (hExact u hu).trans hd1_3) hReg hOdd hGe5
                          simp only [cA, cB, ↓reduceIte]
                          exact hmain5
                    · have hmain_d1 := lemma_all_d1 hΔ hd1_pos hd1_lt G hConn hMax hex2 hExact hNotK hOddC
                      by_cases h52 : Δ = 5 ∧ d₁ = 2
                      · rcases h52 with ⟨rfl, hd2⟩
                        simp only [cA, cB, ↓reduceIte]
                        rw [hd2] at hmain_d1
                        norm_num at hmain_d1 ⊢
                        exact hmain_d1
                      · have hbridge := all_d1_bound_to_main hΔ hd1_pos hd1_lt h52
                        have hpos_coef : 0 < (d₁ + 1) * (Δ - d₁) := Nat.mul_pos (by omega) (by omega)
                        have key_mul : (d₁ + 1) * (Δ - d₁) * ((cA Δ + cB Δ) * G.indepDominationNumber) ≤
                            (d₁ + 1) * (Δ - d₁) * (cA Δ * Fintype.card V) := by
                          calc (d₁ + 1) * (Δ - d₁) * ((cA Δ + cB Δ) * G.indepDominationNumber)
                              = (cA Δ + cB Δ) * ((d₁ + 1) * (Δ - d₁) * G.indepDominationNumber) := by ring
                            _ ≤ (cA Δ + cB Δ) * (((d₁ + 1) * (Δ - d₁) - (Δ - 1)) * Fintype.card V) :=
                                Nat.mul_le_mul_left _ hmain_d1
                            _ = ((cA Δ + cB Δ) * ((d₁ + 1) * (Δ - d₁) - (Δ - 1))) * Fintype.card V := by ring
                            _ ≤ (cA Δ * ((d₁ + 1) * (Δ - d₁))) * Fintype.card V :=
                                Nat.mul_le_mul_right _ hbridge
                            _ = (d₁ + 1) * (Δ - d₁) * (cA Δ * Fintype.card V) := by ring
                        exact Nat.le_of_mul_le_mul_left key_mul hpos_coef
            · have hcard_le2 : Fintype.card V ≤ 2 :=
                card_le_two_of_connected_deg_le_one G hConn fun v => by
                  by_contra hlt; exact hex2 ⟨v, by omega⟩
              have hi_le1 : G.indepDominationNumber ≤ 1 := by
                obtain ⟨v₀⟩ := hEmpty
                have hdom : ∀ w : V, w ∈ ({v₀} : Finset V) ∨ ∃ u ∈ ({v₀} : Finset V), G.Adj w u := by
                  intro w
                  by_cases hwv : w = v₀
                  · exact Or.inl (Finset.mem_singleton.mpr hwv)
                  · right
                    have hvw : G.Adj w v₀ := by
                      obtain ⟨p⟩ := hConn.preconnected w v₀
                      rcases p.toPath with ⟨p', hp'⟩
                      cases p' with
                      | nil => exact (hwv rfl).elim
                      | @cons _ u _ hwu q =>
                        cases q with
                        | nil => exact hwu
                        | @cons _ z _ huz q' =>
                          exfalso
                          have hnd := hp'.support_nodup
                          simp only [Walk.support_cons, List.nodup_cons] at hnd
                          have hne_wz : w ≠ z := fun hwz => hnd.1 (List.mem_cons_of_mem u (hwz ▸ q'.start_mem_support))
                          exact hex2 ⟨u, two_le_degree_of_adj_ne hwu.symm huz hne_wz⟩
                    exact ⟨v₀, Finset.mem_singleton_self _, hvw⟩
                have hind : G.IsIndepSet (({v₀} : Finset V) : Set V) := fun _ ha _ hb hne => by
                  simp only [Finset.mem_coe, Finset.mem_singleton] at ha hb
                  exact (hne (ha.trans hb.symm)).elim
                exact le_trans (indepDominationNumber_le_of_isIndepDominating G hind hdom)
                  (Finset.card_singleton v₀).le
              by_cases h1 : Fintype.card V = 1
              · exfalso
                apply hSp
                refine ⟨hConn, fun v hc => by
                  obtain ⟨w, hvw, _⟩ := hc
                  exact (G.ne_of_adj hvw (Fintype.card_le_one_iff.mp h1.le v w)).elim,
                  fun a b hab => (G.ne_of_adj hab (Fintype.card_le_one_iff.mp h1.le a b)).elim,
                  fun c => by
                    obtain ⟨⟨v₀, w₀, hvw, _⟩, _⟩ := c.exists_rep
                    exact (G.ne_of_adj hvw (Fintype.card_le_one_iff.mp h1.le v₀ w₀)).elim⟩
              · have hcard_eq2 : Fintype.card V = 2 := by
                  have := Fintype.card_pos (α := V)
                  omega
                have := cB_le_cA hΔ
                rw [hcard_eq2]
                nlinarith
          · push Not at hHasDeg1
            obtain ⟨v, hv2, h0⟩ := hHasDeg1
            have hv_deg1 : deg1Count G v = 0 := by omega
            refine claim_degree1 hΔ G hConn hMax hSp v hv2 hv_deg1 fun H _ hH_lt hH_max => ?_
            exact IH (Fintype.card V + H.edgeFinset.card) (by omega) H le_rfl hΔ hH_max
      · obtain ⟨v₀⟩ := hEmpty
        let c₀ := G.connectedComponentMk v₀
        let s : Finset V := compVerts G c₀
        let t : Finset V := Finset.univ \ s
        have hs_ne : s.Nonempty := ⟨v₀, mem_compVerts.mpr rfl⟩
        have ht_ne : t.Nonempty := by
          by_contra ht0
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
            Finset.univ_subset_iff] at ht0
          apply hConn
          have : Nonempty V := ⟨v₀⟩
          refine ⟨fun a b => ?_⟩
          have ha : G.connectedComponentMk a = c₀ := mem_compVerts.mp ((Finset.ext_iff.mp ht0 a).mpr (Finset.mem_univ a))
          have hb : G.connectedComponentMk b = c₀ := mem_compVerts.mp ((Finset.ext_iff.mp ht0 b).mpr (Finset.mem_univ b))
          exact ConnectedComponent.exact (ha.trans hb.symm)
        have hdisj : Disjoint s t := disjoint_sdiff_self_right
        have hunion : s ∪ t = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have hnoedge : ∀ u ∈ s, ∀ w ∈ t, ¬ G.Adj u w := fun u hu w hw hadj => by
          have hw_s : w ∈ s := mem_compVerts.mpr
            ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans (mem_compVerts.mp hu))
          exact (Finset.mem_sdiff.mp hw).2 hw_s
        have hsum_card := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ] at hsum_card
        have hs_pos : 0 < s.card := Finset.card_pos.mpr hs_ne
        have ht_pos : 0 < t.card := Finset.card_pos.mpr ht_ne
        have hcs : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
        have hct : Fintype.card (t : Set V) = t.card := Fintype.card_coe t
        have hs_lt : Fintype.card (s : Set V) + (G.induce (s : Set V)).edgeFinset.card < m := by
          have := card_edgeFinset_induce_le G s
          rw [hcs]
          omega
        have ht_lt : Fintype.card (t : Set V) + (G.induce (t : Set V)).edgeFinset.card < m := by
          have := card_edgeFinset_induce_le G t
          rw [hct]
          omega
        have hIH_s := IH _ hs_lt (G.induce (s : Set V)) le_rfl hΔ
          (fun x => le_trans (degree_induce_le G s x) (hMax x.1))
        have hIH_t := IH _ ht_lt (G.induce (t : Set V)) le_rfl hΔ
          (fun x => le_trans (degree_induce_le G t x) (hMax x.1))
        rw [hcs] at hIH_s
        rw [hct] at hIH_t
        rw [indepDominationNumber_eq_add_of_partition G s t hdisj hunion hnoedge,
          numSpecialComp_eq_add_of_partition G s t hdisj hunion hnoedge]
        nlinarith

/-- **Theorem 4.1** (`arXiv:2202.09594`): for any finite graph `G` with maximum degree `≤ Δ`
(`Δ ≥ 4`), `(cA Δ + cB Δ) * i(G) ≤ cA Δ * |V| + cB Δ * numSpecialComp Δ G`. -/
theorem thm_main {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : 4 ≤ Δ) (hMax : ∀ v : V, G.degree v ≤ Δ) :
    (cA Δ + cB Δ) * G.indepDominationNumber ≤
      cA Δ * Fintype.card V + cB Δ * numSpecialComp Δ G :=
  thm_main_aux (Fintype.card V + G.edgeFinset.card) G le_rfl hΔ hMax

end MainTheoremProof

section CorollaryAndChallenges

/-- **Corollary 1.3** (`arXiv:2202.09594`) / **Cho–Choi–Park Conjecture 1.6** (unified form):
For every finite graph `G` with no isolated vertices (`0 < G.minDegree`) and `D := G.maxDegree`,
`(D ^ 2 / 4 + D + 1) * i(G) ≤ (D ^ 2 / 4 + 1) * |V|`. -/
theorem indepDominationNumber_le_of_minDegree_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hIso : 0 < G.minDegree) :
    let D := G.maxDegree
    (D ^ 2 / 4 + D + 1) * G.indepDominationNumber ≤ (D ^ 2 / 4 + 1) * Fintype.card V := by
  classical
  dsimp only
  by_cases hEmpty : IsEmpty V
  · rw [indepDominationNumber_of_isEmpty G, Nat.mul_zero]; omega
  · rw [not_isEmpty_iff] at hEmpty
    have hPosDeg : ∀ v : V, 0 < G.degree v := fun v =>
      lt_of_lt_of_le hIso (G.minDegree_le_degree v)
    by_cases hSub : G.maxDegree ≤ 3
    · have h2i := subcubic_indepDominationNumber G hSub hPosDeg
      obtain ⟨v₀⟩ := hEmpty
      have hD_pos : 1 ≤ G.maxDegree :=
        le_trans (hPosDeg v₀) (G.degree_le_maxDegree v₀)
      have hD_cases : G.maxDegree = 1 ∨ G.maxDegree = 2 ∨ G.maxDegree = 3 := by omega
      rcases hD_cases with h | h | h <;> rw [h] <;> omega
    · set Δ := G.maxDegree
      have hΔ : 4 ≤ Δ := by omega
      let specC : Finset G.ConnectedComponent :=
        (allComponents G).filter fun c : G.ConnectedComponent =>
          IsDeltaSpecial Δ (G.induce (compVerts G c : Set V))
      let S_sp : Finset V := Finset.univ.filter fun v => G.connectedComponentMk v ∈ specC
      let S_rest : Finset V := Finset.univ \ S_sp
      have hdisj : Disjoint S_sp S_rest := disjoint_sdiff_self_right
      have hunion : S_sp ∪ S_rest = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hnoedge : ∀ u ∈ S_sp, ∀ w ∈ S_rest, ¬ G.Adj u w := fun u hu w hw hadj => by
        rw [Finset.mem_sdiff, Finset.mem_filter] at hw
        rw [Finset.mem_filter] at hu
        have hcomp : G.connectedComponentMk w = G.connectedComponentMk u :=
          (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
        exact hw.2 ⟨Finset.mem_univ _, hcomp ▸ hu.2⟩
      have hpart_i := indepDominationNumber_eq_add_of_partition G S_sp S_rest hdisj hunion hnoedge
      have hSsp_bound : ∀ T : Finset G.ConnectedComponent, T ⊆ specC →
          let ST := Finset.univ.filter fun v : V => G.connectedComponentMk v ∈ T
          (Δ ^ 2 / 4 + Δ + 1) * (G.induce (ST : Set V)).indepDominationNumber ≤
            (Δ ^ 2 / 4 + 1) * ST.card := by
        intro T
        induction T using Finset.induction with
        | empty =>
          intro _ ST
          have hST0 : ST = ∅ := by ext v; simp [ST]
          have : IsEmpty (ST : Set V) := ⟨fun ⟨v, hv⟩ => by
            rw [Finset.mem_coe, hST0] at hv; simp at hv⟩
          rw [indepDominationNumber_of_isEmpty, hST0, Finset.card_empty, Nat.mul_zero, Nat.mul_zero]
        | @insert c T' hcT' ih =>
          intro hsub ST
          have hsub' : T' ⊆ specC := Finset.Subset.trans (Finset.subset_insert c T') hsub
          have ih' := ih hsub'
          dsimp only at ih'
          let Sc : Finset V := compVerts G c
          let ST' : Finset V := Finset.univ.filter fun v : V => G.connectedComponentMk v ∈ T'
          have hdisj_c : Disjoint Sc ST' := Finset.disjoint_left.mpr fun v hv1 hv2 => by
            rw [mem_compVerts] at hv1
            rw [Finset.mem_filter] at hv2
            exact hcT' (hv1 ▸ hv2.2)
          have hunion_c : Sc ∪ ST' = ST := by
            ext v
            simp only [Finset.mem_union, mem_compVerts, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, ST, Sc, ST']
          have hnoedge_c : ∀ u ∈ Sc, ∀ w ∈ ST', ¬ G.Adj u w := fun u hu w hw hadj => by
            rw [mem_compVerts] at hu
            rw [Finset.mem_filter] at hw
            have := (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hu
            exact hcT' (this ▸ hw.2)
          have hST_eq : G.induce (ST : Set V) ≃g G.induce ((Sc ∪ ST' : Finset V) : Set V) :=
            { toFun := fun x => ⟨x.1, Finset.mem_coe.mpr ((Finset.ext_iff.mp hunion_c x.1).mpr (Finset.mem_coe.mp x.2))⟩
              invFun := fun x => ⟨x.1, Finset.mem_coe.mpr ((Finset.ext_iff.mp hunion_c x.1).mp (Finset.mem_coe.mp x.2))⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl
              map_rel_iff' := Iff.rfl }
          have hST_indep : (G.induce (ST : Set V)).indepDominationNumber =
              (G.induce (Sc : Set V)).indepDominationNumber +
              (G.induce (ST' : Set V)).indepDominationNumber := by
            have e1 : (G.induce (ST : Set V)).indepDominationNumber =
                (G.induce ((Sc ∪ ST' : Finset V) : Set V)).indepDominationNumber :=
              indepDominationNumber_congr hST_eq
            rw [e1]
            let G_ST := G.induce ((Sc ∪ ST' : Finset V) : Set V)
            let s1 : Finset ((Sc ∪ ST' : Finset V) : Set V) :=
              Finset.univ.filter fun x => x.1 ∈ Sc
            let t1 : Finset ((Sc ∪ ST' : Finset V) : Set V) :=
              Finset.univ.filter fun x => x.1 ∈ ST'
            have hdisj1 : Disjoint s1 t1 := Finset.disjoint_left.mpr fun x h1 h2 =>
              (Finset.disjoint_left.mp hdisj_c) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
            have hunion1 : s1 ∪ t1 = Finset.univ := by
              ext x
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s1, t1]
              exact iff_true_intro (Finset.mem_union.mp x.2)
            have hno1 : ∀ u ∈ s1, ∀ w ∈ t1, ¬ G_ST.Adj u w := fun u hu w hw hadj =>
              hnoedge_c u.1 (Finset.mem_filter.mp hu).2 w.1 (Finset.mem_filter.mp hw).2 hadj
            have hpart1 := indepDominationNumber_eq_add_of_partition G_ST s1 t1 hdisj1 hunion1 hno1
            have es : G_ST.induce (s1 : Set ((Sc ∪ ST' : Finset V) : Set V)) ≃g G.induce (Sc : Set V) :=
              { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
                invFun := fun x => ⟨⟨x.1, Finset.mem_union_left _ x.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }
            have et : G_ST.induce (t1 : Set ((Sc ∪ ST' : Finset V) : Set V)) ≃g G.induce (ST' : Set V) :=
              { toFun := fun x => ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
                invFun := fun x => ⟨⟨x.1, Finset.mem_union_right _ x.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := Iff.rfl }
            rw [hpart1, indepDominationNumber_congr es, indepDominationNumber_congr et]
          have hc_sp : IsDeltaSpecial Δ (G.induce (Sc : Set V)) :=
            (Finset.mem_filter.mp (hsub (Finset.mem_insert_self c T'))).2
          have hcard_Sc : Fintype.card (Sc : Set V) = Sc.card := Fintype.card_coe Sc
          have hc_ge2 : 2 ≤ Fintype.card (Sc : Set V) := by
            obtain ⟨v₀, hv0⟩ := c.exists_rep
            have hv0_Sc : v₀ ∈ Sc := mem_compVerts.mpr hv0
            have hpos := hPosDeg v₀
            rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
            obtain ⟨w₀, hw0⟩ := Finset.card_pos.mp hpos
            rw [SimpleGraph.mem_neighborFinset] at hw0
            have hw0_Sc : w₀ ∈ Sc := mem_compVerts.mpr
              ((ConnectedComponent.connectedComponentMk_eq_of_adj hw0).symm.trans hv0)
            rw [hcard_Sc]
            exact Finset.one_lt_card.mpr ⟨v₀, hv0_Sc, w₀, hw0_Sc, G.ne_of_adj hw0⟩
          have hprop := prop_special hΔ (G.induce (Sc : Set V)) hc_sp
          have hcard_ge := card_ge_of_nontrivial_special hΔ (G.induce (Sc : Set V)) hc_sp hc_ge2
          have hSc_bound : (Δ ^ 2 / 4 + Δ + 1) * (G.induce (Sc : Set V)).indepDominationNumber ≤
              (Δ ^ 2 / 4 + 1) * Sc.card := by
            rw [hcard_Sc] at hprop hcard_ge
            have hmul : (Δ ^ 2 / 4 + Δ) * ((Δ ^ 2 / 4 + Δ + 1) *
                (G.induce (Sc : Set V)).indepDominationNumber) ≤
                (Δ ^ 2 / 4 + Δ) * ((Δ ^ 2 / 4 + 1) * Sc.card) := by
              nlinarith
            exact Nat.le_of_mul_le_mul_left hmul (by omega)
          have hcard_union : Sc.card + ST'.card = ST.card := by
            rw [← hunion_c, Finset.card_union_of_disjoint hdisj_c]
          rw [hST_indep]
          nlinarith
      have hSp := hSsp_bound specC Finset.Subset.rfl
      dsimp only at hSp
      have hRest_sp0 : numSpecialComp Δ (G.induce (S_rest : Set V)) = 0 := by
        have hpart_sp : numSpecialComp Δ G =
            numSpecialComp Δ (G.induce (S_sp : Set V)) + numSpecialComp Δ (G.induce (S_rest : Set V)) :=
          numSpecialComp_eq_add_of_partition G S_sp S_rest hdisj hunion hnoedge
        have hSp_eq : numSpecialComp Δ (G.induce (S_sp : Set V)) = numSpecialComp Δ G := by
          rw [numSpecialComp_eq_filter_card G, numSpecialComp_eq_filter_card (G.induce (S_sp : Set V))]
          let Gsp := G.induce (S_sp : Set V)
          refine Finset.card_bij
            (fun cs _ => Quot.liftOn cs (fun v => G.connectedComponentMk v.1) fun _ _ ⟨q⟩ =>
              ConnectedComponent.eq.mpr ⟨q.map { toFun := Subtype.val, map_rel' := fun h => h }⟩)
            (fun cs _ => by
              obtain ⟨⟨v, hvs⟩, rfl⟩ := cs.exists_rep
              refine Finset.mem_filter.mpr ⟨mem_allComponents G _, ?_⟩
              have hv_spec : G.connectedComponentMk v ∈ specC := (Finset.mem_filter.mp hvs).2
              exact (Finset.mem_filter.mp hv_spec).2)
            (fun c1 _ c2 _ heq => by
              obtain ⟨⟨v1, hv1⟩, rfl⟩ := c1.exists_rep
              obtain ⟨⟨v2, hv2⟩, rfl⟩ := c2.exists_rep
              obtain ⟨q⟩ := ConnectedComponent.exact heq
              have lift_sp : ∀ {a b : V} (r : G.Walk a b) (ha : a ∈ S_sp), Gsp.Reachable ⟨a, ha⟩ ⟨b, by
                  have : G.connectedComponentMk b = G.connectedComponentMk a :=
                    (ConnectedComponent.eq.mpr ⟨r⟩).symm
                  rw [Finset.mem_filter] at ha
                  exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, this ▸ ha.2⟩)⟩ := by
                intro a b r ha
                induction r with
                | nil => exact Reachable.refl _
                | @cons x y _ hxy _ ih =>
                  have hy : y ∈ S_sp := by
                    rw [Finset.mem_filter] at ha
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      ((ConnectedComponent.connectedComponentMk_eq_of_adj hxy).symm ▸ ha.2)⟩
                  exact (show Gsp.Adj ⟨x, ha⟩ ⟨y, hy⟩ from hxy).reachable.trans (ih hy)
              exact ConnectedComponent.eq.mpr (lift_sp q hv1))
            (fun c hc => by
              have hc_spec : c ∈ specC := by
                rw [Finset.mem_filter] at hc
                exact Finset.mem_filter.mpr ⟨mem_allComponents G c, hc.2⟩
              obtain ⟨v, hv⟩ := c.exists_rep
              have hvs : v ∈ S_sp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp only [SimpleGraph.connectedComponentMk]; rw [hv]; exact hc_spec⟩
              refine ⟨Gsp.connectedComponentMk ⟨v, hvs⟩, Finset.mem_filter.mpr ⟨mem_allComponents Gsp _, ?_⟩, hv⟩
              have hc_sp := (Finset.mem_filter.mp hc_spec).2
              let e_ind : G.induce (compVerts G c : Set V) ≃g
                  Gsp.induce (compVerts Gsp (Gsp.connectedComponentMk ⟨v, hvs⟩) : Set (S_sp : Set V)) :=
                { toFun := fun x => ⟨⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      rw [mem_compVerts.mp x.2]; exact hc_spec⟩⟩, by
                    obtain ⟨q⟩ := ConnectedComponent.exact ((mem_compVerts.mp x.2).trans hv.symm)
                    have lift_sp2 : ∀ {a b : V} (r : G.Walk a b) (ha : a ∈ S_sp) (hb : b ∈ S_sp),
                        Gsp.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
                      intro a b r ha hb
                      induction r with
                      | nil => exact Reachable.refl _
                      | @cons s t _ hst _ ih =>
                        have ht : t ∈ S_sp := by
                          rw [Finset.mem_filter] at ha
                          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                            ((ConnectedComponent.connectedComponentMk_eq_of_adj hst).symm ▸ ha.2)⟩
                        exact (show Gsp.Adj ⟨s, ha⟩ ⟨t, ht⟩ from hst).reachable.trans (ih ht hb)
                    exact mem_compVerts.mpr (ConnectedComponent.eq.mpr (lift_sp2 q _ hvs))⟩
                  invFun := fun x => ⟨x.1.1, by
                    obtain ⟨q⟩ := ConnectedComponent.exact (mem_compVerts.mp x.2)
                    exact mem_compVerts.mpr ((ConnectedComponent.eq.mpr
                      ⟨q.map { toFun := Subtype.val, map_rel' := fun h => h }⟩).trans hv)⟩
                  left_inv := fun ⟨_, _⟩ => rfl
                  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                  map_rel_iff' := Iff.rfl }
              exact (isDeltaSpecial_congr e_ind).mp hc_sp)
        omega
      have hRest_main := thm_main (G.induce (S_rest : Set V)) hΔ
        (fun x => le_trans (degree_induce_le G S_rest x) (G.degree_le_maxDegree x.1))
      have hcard_rest : Fintype.card (S_rest : Set V) = S_rest.card := Fintype.card_coe S_rest
      rw [hRest_sp0, Nat.mul_zero, add_zero, hcard_rest] at hRest_main
      have hRest_bound : (Δ ^ 2 / 4 + Δ + 1) * (G.induce (S_rest : Set V)).indepDominationNumber ≤
          (Δ ^ 2 / 4 + 1) * S_rest.card := by
        by_cases h5 : Δ = 5
        · rw [h5] at hRest_main ⊢
          simp only [cA, cB, ↓reduceIte] at hRest_main
          norm_num at hRest_main ⊢
          omega
        · rw [cA_eq_of_ne_five h5, cB_eq_of_ne_five h5] at hRest_main
          have hcard_i := indepDominationNumber_le_card (G.induce (S_rest : Set V))
          rw [hcard_rest] at hcard_i
          nlinarith
      change (Δ ^ 2 / 4 + Δ + 1) * (G.induce (S_sp : Set V)).indepDominationNumber ≤
          (Δ ^ 2 / 4 + 1) * S_sp.card at hSp
      have hcard_union := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ] at hcard_union
      rw [hpart_i, mul_add]
      calc (Δ ^ 2 / 4 + Δ + 1) * (G.induce (S_sp : Set V)).indepDominationNumber +
              (Δ ^ 2 / 4 + Δ + 1) * (G.induce (S_rest : Set V)).indepDominationNumber
          ≤ (Δ ^ 2 / 4 + 1) * S_sp.card + (Δ ^ 2 / 4 + 1) * S_rest.card := add_le_add hSp hRest_bound
        _ = (Δ ^ 2 / 4 + 1) * Fintype.card V := by rw [← mul_add, ← hcard_union]

end CorollaryAndChallenges

end IndepDomination
