module

public import IndepDomination.Defs
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Core Independent Domination Infrastructure and Subcubic Bound

Establishes core properties of `SimpleGraph.indepDominationNumber`, component decomposition,
neighborhood deletion, Lemma 2.1 (`arXiv:2202.09594` edge deletion preserving a vertex degree ≥ 1),
Lemma 2.2 (1-sum formula), and the isolate-free subcubic bound (`Δ ≤ 3 → 2 * i(G) ≤ |V|`).
-/

namespace IndepDomination

open SimpleGraph

section BasicAPI

lemma mem_nb {V : Type*} {G : SimpleGraph V} {v w : V} [Fintype (G.neighborSet v)] :
    w ∈ G.neighborFinset v ↔ G.Adj v w :=
  G.mem_neighborFinset v w

lemma exists_maximal_indepSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset V, G.IsIndepSet (D : Set V) ∧ G.IsDominating (D : Set V) := by
  let S : Finset (Finset V) := Finset.univ.powerset.filter fun A => G.IsIndepSet (A : Set V)
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [SimpleGraph.IsIndepSet]⟩⟩
  obtain ⟨D, hDmem, hDmax⟩ := Finset.exists_max_image S Finset.card hS
  have hDind : G.IsIndepSet (D : Set V) := (Finset.mem_filter.mp hDmem).2
  refine ⟨D, hDind, fun v => ?_⟩
  by_cases hv : v ∈ D
  · exact Or.inl hv
  · right
    by_contra hno
    push Not at hno
    have hins : insert v D ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      rw [G.isIndepSet_iff] at hDind ⊢
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact (hxy rfl).elim
      · exact hno y hy
      · exact fun h => hno x hx h.symm
      · exact hDind hx hy hxy
    have hcard := hDmax (insert v D) hins
    rw [Finset.card_insert_of_notMem hv] at hcard
    omega

lemma exists_isNIndepDominatingSet_indepDominationNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset V, G.IsNIndepDominatingSet G.indepDominationNumber D := by
  obtain ⟨D₀, hInd, hDom⟩ := exists_maximal_indepSet G
  have hne : {n | ∃ D : Finset V, G.IsNIndepDominatingSet n D}.Nonempty :=
    ⟨D₀.card, D₀, hInd, hDom, rfl⟩
  exact Nat.sInf_mem hne

lemma indepDominationNumber_le_of_isIndepDominating {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {D : Finset V}
    (hInd : G.IsIndepSet (D : Set V)) (hDom : G.IsDominating (D : Set V)) :
    G.indepDominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D, hInd, hDom, rfl⟩

lemma indepDominationNumber_le_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepDominationNumber ≤ Fintype.card V := by
  obtain ⟨D, hInd, hDom⟩ := exists_maximal_indepSet G
  exact (indepDominationNumber_le_of_isIndepDominating G hInd hDom).trans (Finset.card_le_univ D)

lemma indepDominationNumber_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.indepDominationNumber = H.indepDominationNumber := by
  apply le_antisymm
  · obtain ⟨D, hInd, hDom, hcard⟩ := exists_isNIndepDominatingSet_indepDominationNumber H
    let D' : Finset V := D.image e.symm
    have hInd' : G.IsIndepSet (D' : Set V) := by
      rw [G.isIndepSet_iff]
      intro x hx y hy hxy
      simp only [D', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      intro hadj
      have hne' : x' ≠ y' := fun h => hxy (congrArg e.symm h)
      have hadj' : H.Adj x' y' := by simpa [e.symm.map_adj_iff] using hadj
      exact (H.isIndepSet_iff.mp hInd) hx' hy' hne' hadj'
    have hDom' : G.IsDominating (D' : Set V) := fun v => by
      rcases hDom (e v) with hmem | ⟨w, hw, hadj⟩
      · left
        simp only [D', Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨e v, hmem, e.symm_apply_apply v⟩
      · right
        refine ⟨e.symm w, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw), ?_⟩
        rw [← e.map_adj_iff, e.apply_symm_apply]
        exact hadj
    exact (indepDominationNumber_le_of_isIndepDominating G hInd' hDom').trans
      (Finset.card_image_le.trans (le_of_eq hcard))
  · obtain ⟨D, hInd, hDom, hcard⟩ := exists_isNIndepDominatingSet_indepDominationNumber G
    let D' : Finset W := D.image e
    have hInd' : H.IsIndepSet (D' : Set W) := by
      rw [H.isIndepSet_iff]
      intro x hx y hy hxy
      simp only [D', Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      intro hadj
      have hne' : x' ≠ y' := fun h => hxy (congrArg e h)
      have hadj' : G.Adj x' y' := e.map_adj_iff.mp hadj
      exact (G.isIndepSet_iff.mp hInd) hx' hy' hne' hadj'
    have hDom' : H.IsDominating (D' : Set W) := fun w => by
      rcases hDom (e.symm w) with hmem | ⟨v, hv, hadj⟩
      · left
        simp only [D', Finset.coe_image, Set.mem_image, Finset.mem_coe]
        exact ⟨e.symm w, hmem, e.apply_symm_apply w⟩
      · right
        refine ⟨e v, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv), ?_⟩
        rw [← e.symm.map_adj_iff, e.symm_apply_apply]
        exact hadj
    exact (indepDominationNumber_le_of_isIndepDominating H hInd' hDom').trans
      (Finset.card_image_le.trans (le_of_eq hcard))

@[simp]
lemma indepDominationNumber_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V]
    [IsEmpty V] (G : SimpleGraph V) :
    G.indepDominationNumber = 0 := by
  have h0 : G.IsNIndepDominatingSet 0 (∅ : Finset V) :=
    ⟨by simp [SimpleGraph.IsIndepSet], fun v => isEmptyElim v, rfl⟩
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, h0⟩)

end BasicAPI

section PartitionAndDeletion

lemma indepDominationNumber_eq_add_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V)
    (hdisj : Disjoint s t) (huniv : s ∪ t = Finset.univ)
    (hnoedge : ∀ u ∈ s, ∀ v ∈ t, ¬ G.Adj u v) :
    G.indepDominationNumber =
      (G.induce (s : Set V)).indepDominationNumber +
        (G.induce (t : Set V)).indepDominationNumber := by
  apply le_antisymm
  · obtain ⟨D₁, hInd₁, hDom₁, hcard₁⟩ :=
      exists_isNIndepDominatingSet_indepDominationNumber (G.induce (s : Set V))
    obtain ⟨D₂, hInd₂, hDom₂, hcard₂⟩ :=
      exists_isNIndepDominatingSet_indepDominationNumber (G.induce (t : Set V))
    let D : Finset V := D₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      D₂.map ⟨Subtype.val, Subtype.val_injective⟩
    have hD_ind : G.IsIndepSet (D : Set V) := by
      rw [G.isIndepSet_iff]
      intro x hx y hy hxy hadj
      simp only [D, Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
        Set.mem_union, Set.mem_image, Finset.mem_coe] at hx hy
      rcases hx with ⟨⟨x, hxs⟩, hx₁, rfl⟩ | ⟨⟨x, hxt⟩, hx₂, rfl⟩
      · rcases hy with ⟨⟨y, hys⟩, hy₁, rfl⟩ | ⟨⟨y, hyt⟩, hy₂, rfl⟩
        · exact ((G.induce _).isIndepSet_iff.mp hInd₁) hx₁ hy₁
            (fun h => hxy (congrArg Subtype.val h)) hadj
        · exact hnoedge x hxs y hyt hadj
      · rcases hy with ⟨⟨y, hys⟩, hy₁, rfl⟩ | ⟨⟨y, hyt⟩, hy₂, rfl⟩
        · exact hnoedge y hys x hxt hadj.symm
        · exact ((G.induce _).isIndepSet_iff.mp hInd₂) hx₂ hy₂
            (fun h => hxy (congrArg Subtype.val h)) hadj
    have hD_dom : G.IsDominating (D : Set V) := fun v => by
      have hv : v ∈ s ∪ t := huniv ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv with hvs | hvt
      · rcases hDom₁ ⟨v, hvs⟩ with hmem | ⟨w, hw, hadj⟩
        · left
          simp only [D, Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
            Set.mem_union, Set.mem_image, Finset.mem_coe]
          exact Or.inl ⟨⟨v, hvs⟩, hmem, rfl⟩
        · right
          refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨w, hw, rfl⟩)), hadj⟩
      · rcases hDom₂ ⟨v, hvt⟩ with hmem | ⟨w, hw, hadj⟩
        · left
          simp only [D, Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
            Set.mem_union, Set.mem_image, Finset.mem_coe]
          exact Or.inr ⟨⟨v, hvt⟩, hmem, rfl⟩
        · right
          refine ⟨w.1, Finset.mem_coe.mpr (Finset.mem_union_right _
            (Finset.mem_map.mpr ⟨w, hw, rfl⟩)), hadj⟩
    refine (indepDominationNumber_le_of_isIndepDominating G hD_ind hD_dom).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    simp [hcard₁, hcard₂]
  · obtain ⟨D, hInd, hDom, hcard⟩ := exists_isNIndepDominatingSet_indepDominationNumber G
    let D₁ : Finset (s : Set V) := Finset.univ.filter fun x => x.1 ∈ D
    let D₂ : Finset (t : Set V) := Finset.univ.filter fun x => x.1 ∈ D
    have hInd₁ : (G.induce (s : Set V)).IsIndepSet (D₁ : Set (s : Set V)) := by
      rw [SimpleGraph.isIndepSet_iff]
      intro x hx y hy hxy hadj
      simp only [D₁, Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      exact (G.isIndepSet_iff.mp hInd) hx.2 hy.2 (fun h => hxy (Subtype.ext h)) hadj
    have hDom₁ : (G.induce (s : Set V)).IsDominating (D₁ : Set (s : Set V)) := fun x => by
      rcases hDom x.1 with hmem | ⟨w, hw, hadj⟩
      · left; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      · have hws : w ∈ s := by
          have hw' : w ∈ s ∪ t := huniv ▸ Finset.mem_univ w
          rcases Finset.mem_union.mp hw' with h1 | h2
          · exact h1
          · exact (hnoedge x.1 x.2 w h2 hadj).elim
        right
        exact ⟨⟨w, hws⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩), hadj⟩
    have hInd₂ : (G.induce (t : Set V)).IsIndepSet (D₂ : Set (t : Set V)) := by
      rw [SimpleGraph.isIndepSet_iff]
      intro x hx y hy hxy hadj
      simp only [D₂, Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      exact (G.isIndepSet_iff.mp hInd) hx.2 hy.2 (fun h => hxy (Subtype.ext h)) hadj
    have hDom₂ : (G.induce (t : Set V)).IsDominating (D₂ : Set (t : Set V)) := fun x => by
      rcases hDom x.1 with hmem | ⟨w, hw, hadj⟩
      · left; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
      · have hwt : w ∈ t := by
          have hw' : w ∈ s ∪ t := huniv ▸ Finset.mem_univ w
          rcases Finset.mem_union.mp hw' with h1 | h2
          · exact (hnoedge w h1 x.1 x.2 hadj.symm).elim
          · exact h2
        right
        exact ⟨⟨w, hwt⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩), hadj⟩
    have h1 := indepDominationNumber_le_of_isIndepDominating (G.induce (s : Set V)) hInd₁ hDom₁
    have h2 := indepDominationNumber_le_of_isIndepDominating (G.induce (t : Set V)) hInd₂ hDom₂
    have hm1 : D₁.card = (D ∩ s).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
        (fun x _ y _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_inter.mp hv).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).1⟩, rfl⟩)
    have hm2 : D₂.card = (D ∩ t).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
        (fun x _ y _ h => Subtype.ext h)
        (fun v hv => ⟨⟨v, (Finset.mem_inter.mp hv).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).1⟩, rfl⟩)
    have hDsplit : (D ∩ s).card + (D ∩ t).card = D.card := by
      rw [← Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)]
      congr 1
      rw [← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
    omega

lemma indepDominationNumber_le_induce_compl_closedNbr_add_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.indepDominationNumber ≤
      (G.induce {u : V | u ≠ v ∧ ¬ G.Adj v u}).indepDominationNumber + 1 := by
  let S_rest : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
  obtain ⟨D, hInd, hDom, hcard⟩ :=
    exists_isNIndepDominatingSet_indepDominationNumber (G.induce S_rest)
  let D' : Finset V := insert v (D.map ⟨Subtype.val, Subtype.val_injective⟩)
  have hD'_ind : G.IsIndepSet (D' : Set V) := by
    rw [G.isIndepSet_iff]
    intro x hx y hy hxy hadj
    simp only [D', Finset.coe_insert, Finset.coe_map, Function.Embedding.coeFn_mk,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe] at hx hy
    rcases hx with rfl | ⟨⟨x, hxs⟩, hxD, rfl⟩
    · rcases hy with rfl | ⟨⟨y, hys⟩, _, rfl⟩
      · exact (hxy rfl).elim
      · exact hys.2 hadj
    · rcases hy with rfl | ⟨⟨y, hys⟩, hyD, rfl⟩
      · exact hxs.2 hadj.symm
      · exact ((G.induce S_rest).isIndepSet_iff.mp hInd) hxD hyD
          (fun h => hxy (congrArg Subtype.val h)) hadj
  have hD'_dom : G.IsDominating (D' : Set V) := fun u => by
    by_cases huv : u = v
    · subst huv
      exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    · by_cases hadj : G.Adj v u
      · right
        exact ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hadj.symm⟩
      · have hu : u ∈ S_rest := ⟨huv, hadj⟩
        rcases hDom ⟨u, hu⟩ with hmem | ⟨w, hw, hadjw⟩
        · left
          exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨⟨u, hu⟩, hmem, rfl⟩))
        · right
          exact ⟨w.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
            (Finset.mem_map.mpr ⟨w, hw, rfl⟩)), hadjw⟩
  refine (indepDominationNumber_le_of_isIndepDominating G hD'_ind hD'_dom).trans ?_
  refine (Finset.card_insert_le _ _).trans ?_
  simp [S_rest, hcard]

/-- **Lemma 2.1** (`arXiv:2202.09594`): Deleting all edges incident to a vertex `w` except
one edge `s(w, u)` cannot decrease the independent domination number. -/
theorem indepDominationNumber_le_deleteEdges_except {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w u : V) (hwu : G.Adj w u) :
    let G' := G.deleteEdges {e : Sym2 V | ∃ x : V, x ≠ u ∧ G.Adj w x ∧ e = s(w, x)}
    G.indepDominationNumber ≤ G'.indepDominationNumber := by
  intro G'
  classical
  have hG'_adj : ∀ a b : V, G'.Adj a b ↔
      G.Adj a b ∧ ¬ (∃ x : V, x ≠ u ∧ G.Adj w x ∧ s(a, b) = s(w, x)) := by
    intro a b
    simp [G', SimpleGraph.deleteEdges_adj]
  have hG'_wu : G'.Adj w u := by
    rw [hG'_adj]
    refine ⟨hwu, ?_⟩
    rintro ⟨x, hxu, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, hu1⟩ | ⟨hw1, hu1⟩
    · exact hxu hu1.symm
    · exact hxu (hu1.trans hw1).symm
  have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
  have hG'_other : ∀ a b : V, a ≠ w → b ≠ w → G.Adj a b → G'.Adj a b := by
    intro a b haw hbw hab
    rw [hG'_adj]
    refine ⟨hab, ?_⟩
    rintro ⟨x, _, _, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact haw rfl
    · exact hbw rfl
  have hG'_w_only_u : ∀ v : V, G'.Adj v w → v = u := by
    intro v hvw
    by_contra hvu
    have hvwG : G.Adj v w := hG'_le hvw
    exact (hG'_adj v w).mp hvw |>.2 ⟨v, hvu, hvwG.symm, Sym2.eq_swap⟩
  obtain ⟨S, hIndS, hDomS, hcardS⟩ := exists_isNIndepDominatingSet_indepDominationNumber G'
  have hDomS_G : G.IsDominating (S : Set V) := fun v => by
    rcases hDomS v with hv | ⟨y, hy, hadj⟩
    · exact Or.inl hv
    · exact Or.inr ⟨y, hy, hG'_le hadj⟩
  by_cases hIndS_G : G.IsIndepSet (S : Set V)
  · exact (indepDominationNumber_le_of_isIndepDominating G hIndS_G hDomS_G).trans (le_of_eq hcardS)
  · rw [G.isIndepSet_iff] at hIndS_G
    dsimp only [Set.Pairwise] at hIndS_G
    push Not at hIndS_G
    obtain ⟨a, ha, b, hb, hab, hG_ab⟩ := hIndS_G
    have hnot_ab : ¬ G'.Adj a b := (G'.isIndepSet_iff.mp hIndS) ha hb hab
    have hex_del : ∃ x : V, x ≠ u ∧ G.Adj w x ∧ s(a, b) = s(w, x) := by
      by_contra hnone
      exact hnot_ab ((hG'_adj a b).mpr ⟨hG_ab, hnone⟩)
    obtain ⟨x, hxu, hwx, heq⟩ := hex_del
    have hw_mem : w ∈ S := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hx_mem : x ∈ S := by
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hu_not : u ∉ S := fun hu_mem =>
      (G'.isIndepSet_iff.mp hIndS) hw_mem hu_mem hwu.ne hG'_wu
    let S' : Finset V := S.erase w
    have hx_mem' : x ∈ S' := Finset.mem_erase.mpr ⟨hwx.ne', hx_mem⟩
    have hS'_ind : G.IsIndepSet (S' : Set V) := by
      rw [G.isIndepSet_iff]
      intro p hp q hq hpq hpqG
      simp only [S', Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe] at hp hq
      exact (G'.isIndepSet_iff.mp hIndS) hp.1 hq.1 hpq (hG'_other p q hp.2 hq.2 hpqG)
    by_cases hS'_u : ∃ z ∈ S', G.Adj u z
    · obtain ⟨z, hz, huz⟩ := hS'_u
      have hS'_dom : G.IsDominating (S' : Set V) := fun v => by
        by_cases hvw : v = w
        · subst hvw
          exact Or.inr ⟨x, Finset.mem_coe.mpr hx_mem', hwx⟩
        · by_cases hvu : v = u
          · subst hvu
            exact Or.inr ⟨z, Finset.mem_coe.mpr hz, huz⟩
          · rcases hDomS v with hv | ⟨y, hy, hvy⟩
            · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hvw, hv⟩))
            · have hyw : y ≠ w := fun hyw => by
                subst hyw
                exact hvu (hG'_w_only_u v hvy)
              exact Or.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hyw, hy⟩), hG'_le hvy⟩
      have hle := indepDominationNumber_le_of_isIndepDominating G hS'_ind hS'_dom
      have hcard' : S'.card ≤ S.card := Finset.card_erase_le
      omega
    · push Not at hS'_u
      let S'' : Finset V := insert u S'
      have hS''_ind : G.IsIndepSet (S'' : Set V) := by
        rw [G.isIndepSet_iff]
        intro p hp q hq hpq hpqG
        simp only [S'', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
        rcases hp with rfl | hp <;> rcases hq with rfl | hq
        · exact (hpq rfl).elim
        · exact hS'_u q hq hpqG
        · exact hS'_u p hp hpqG.symm
        · exact (G.isIndepSet_iff.mp hS'_ind) hp hq hpq hpqG
      have hS''_dom : G.IsDominating (S'' : Set V) := fun v => by
        by_cases hvw : v = w
        · subst hvw
          exact Or.inr ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hwu⟩
        · by_cases hvu : v = u
          · subst hvu
            exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
          · rcases hDomS v with hv | ⟨y, hy, hvy⟩
            · exact Or.inl (Finset.mem_coe.mpr
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvw, hv⟩)))
            · have hyw : y ≠ w := fun hyw => by
                subst hyw
                exact hvu (hG'_w_only_u v hvy)
              exact Or.inr ⟨y, Finset.mem_coe.mpr
                (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyw, hy⟩)), hG'_le hvy⟩
      have hle := indepDominationNumber_le_of_isIndepDominating G hS''_ind hS''_dom
      have hu_not' : u ∉ S' := fun hu => hu_not (Finset.mem_erase.mp hu).2
      have hcard_eq : S''.card = S.card := by
        rw [Finset.card_insert_of_notMem hu_not', Finset.card_erase_of_mem hw_mem]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨w, hw_mem⟩
        omega
      omega

/-- **Lemma 2.2** (`arXiv:2202.09594`): Independent domination number of a 1-sum at `v`
when the second summand admits a minimum independent dominating set `S₂ ∋ v` whose other vertices
dominate the rest of the second summand. -/
theorem indepDominationNumber_one_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (V₁ V₂ : Finset V) (v : V)
    (hv1 : v ∈ V₁) (hv2 : v ∈ V₂)
    (hinter : V₁ ∩ V₂ = {v}) (huniv : V₁ ∪ V₂ = Finset.univ)
    (hnoedge : ∀ a ∈ V₁, ∀ b ∈ V₂, G.Adj a b → a = v ∨ b = v)
    (S₂ : Finset (V₂ : Set V))
    (hS2 : (G.induce (V₂ : Set V)).IsNIndepDominatingSet
      (G.induce (V₂ : Set V)).indepDominationNumber S₂)
    (hvS2 : (⟨v, hv2⟩ : (V₂ : Set V)) ∈ S₂)
    (hS2_dom_rest : ∀ x : (V₂ : Set V), x.1 ≠ v →
      x ∈ S₂ ∨ ∃ y ∈ S₂, y.1 ≠ v ∧ (G.induce (V₂ : Set V)).Adj x y) :
    G.indepDominationNumber =
      (G.induce (V₁ : Set V)).indepDominationNumber +
        (G.induce (V₂ : Set V)).indepDominationNumber - 1 := by
  classical
  let G₁ := G.induce (V₁ : Set V)
  let G₂ := G.induce (V₂ : Set V)
  have hge_pos : 1 ≤ G₂.indepDominationNumber := by
    rw [← hS2.card_eq]
    exact Finset.card_pos.mpr ⟨⟨v, hv2⟩, hvS2⟩
  apply le_antisymm
  · obtain ⟨S₁, hInd₁, hDom₁, hcard₁⟩ := exists_isNIndepDominatingSet_indepDominationNumber G₁
    let S₂' := S₂.erase ⟨v, hv2⟩
    let S : Finset V := S₁.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
      S₂'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_ind : G.IsIndepSet (S : Set V) := by
      rw [G.isIndepSet_iff]
      intro a ha b hb hab hadj
      simp only [S, Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
        Set.mem_union, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with ⟨⟨a, ha1⟩, haS1, rfl⟩ | ⟨⟨a, ha2⟩, haS2, rfl⟩
      · rcases hb with ⟨⟨b, hb1⟩, hbS1, rfl⟩ | ⟨⟨b, hb2⟩, hbS2, rfl⟩
        · exact (G₁.isIndepSet_iff.mp hInd₁) haS1 hbS1
            (fun h => hab (congrArg Subtype.val h)) hadj
        · have hbv : b ≠ v := fun h => by
            subst h
            exact (Finset.mem_erase.mp hbS2).1 rfl
          rcases hnoedge a ha1 b hb2 hadj with rfl | hb_eq
          · have hbS2' : (⟨b, hb2⟩ : (V₂ : Set V)) ∈ S₂ := (Finset.mem_erase.mp hbS2).2
            exact (G₂.isIndepSet_iff.mp hS2.isIndep) hvS2 hbS2'
              (fun h => hbv (congrArg Subtype.val h.symm)) hadj
          · exact hbv hb_eq
      · rcases hb with ⟨⟨b, hb1⟩, hbS1, rfl⟩ | ⟨⟨b, hb2⟩, hbS2, rfl⟩
        · have hav : a ≠ v := fun h => by
            subst h
            exact (Finset.mem_erase.mp haS2).1 rfl
          rcases hnoedge b hb1 a ha2 hadj.symm with rfl | ha_eq
          · have haS2' : (⟨a, ha2⟩ : (V₂ : Set V)) ∈ S₂ := (Finset.mem_erase.mp haS2).2
            exact (G₂.isIndepSet_iff.mp hS2.isIndep) hvS2 haS2'
              (fun h => hav (congrArg Subtype.val h.symm)) hadj.symm
          · exact hav ha_eq
        · exact (G₂.isIndepSet_iff.mp hS2.isIndep)
            (Finset.mem_erase.mp haS2).2 (Finset.mem_erase.mp hbS2).2
            (fun h => hab (congrArg Subtype.val h)) hadj
    have hS_dom : G.IsDominating (S : Set V) := fun x => by
      have hx : x ∈ V₁ ∪ V₂ := huniv ▸ Finset.mem_univ x
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases hDom₁ ⟨x, hx1⟩ with hmem | ⟨y, hy, hadj⟩
        · left
          simp only [S, Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
            Set.mem_union, Set.mem_image, Finset.mem_coe]
          exact Or.inl ⟨⟨x, hx1⟩, hmem, rfl⟩
        · right
          refine ⟨y.1, Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨y, hy, rfl⟩)), hadj⟩
      · by_cases hxv : x = v
        · rcases hDom₁ ⟨v, hv1⟩ with hmem | ⟨y, hy, hadj⟩
          · left
            simp only [S, Finset.coe_union, Finset.coe_map, Function.Embedding.coeFn_mk,
              Set.mem_union, Set.mem_image, Finset.mem_coe, hxv]
            exact Or.inl ⟨⟨v, hv1⟩, hmem, rfl⟩
          · right
            refine ⟨y.1, Finset.mem_coe.mpr (Finset.mem_union_left _
              (Finset.mem_map.mpr ⟨y, hy, rfl⟩)), hxv.symm ▸ hadj⟩
        · rcases hS2_dom_rest ⟨x, hx2⟩ hxv with hmem | ⟨y, hy, hyv, hadj⟩
          · left
            have hxS2' : (⟨x, hx2⟩ : (V₂ : Set V)) ∈ S₂' :=
              Finset.mem_erase.mpr ⟨fun h => hxv (congrArg Subtype.val h), hmem⟩
            exact Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨⟨x, hx2⟩, hxS2', rfl⟩))
          · right
            have hyS2' : y ∈ S₂' :=
              Finset.mem_erase.mpr ⟨fun h => hyv (congrArg Subtype.val h), hy⟩
            exact ⟨y.1, Finset.mem_coe.mpr (Finset.mem_union_right _
              (Finset.mem_map.mpr ⟨y, hyS2', rfl⟩)), hadj⟩
    have hle := indepDominationNumber_le_of_isIndepDominating G hS_ind hS_dom
    have hcard_le : S.card ≤ G₁.indepDominationNumber + G₂.indepDominationNumber - 1 := by
      refine (Finset.card_union_le _ _).trans ?_
      simp only [Finset.card_map, S₂', Finset.card_erase_of_mem hvS2, hcard₁, hS2.card_eq]
      dsimp only [G₁, G₂] at *
      omega
    exact hle.trans hcard_le
  · obtain ⟨S, hInd, hDom, hcard⟩ := exists_isNIndepDominatingSet_indepDominationNumber G
    let A : Finset (V₁ : Set V) := Finset.univ.filter fun x => x.1 ∈ S
    let B : Finset (V₂ : Set V) := Finset.univ.filter fun x => x.1 ∈ S
    have hIndA : G₁.IsIndepSet (A : Set (V₁ : Set V)) := by
      rw [G₁.isIndepSet_iff]
      intro a ha b hb hab hadj
      simp only [A, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      exact (G.isIndepSet_iff.mp hInd) ha.2 hb.2 (fun h => hab (Subtype.ext h)) hadj
    have hIndB : G₂.IsIndepSet (B : Set (V₂ : Set V)) := by
      rw [G₂.isIndepSet_iff]
      intro a ha b hb hab hadj
      simp only [B, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
      exact (G.isIndepSet_iff.mp hInd) ha.2 hb.2 (fun h => hab (Subtype.ext h)) hadj
    have hdom_or_not1 : ∀ x : (V₁ : Set V), x.1 ≠ v →
        x ∈ A ∨ ∃ y ∈ A, G₁.Adj x y := fun x hxv => by
      rcases hDom x.1 with hmem | ⟨w, hw, hadj⟩
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      · have hw1 : w ∈ V₁ := by
          have hw' : w ∈ V₁ ∪ V₂ := huniv ▸ Finset.mem_univ w
          rcases Finset.mem_union.mp hw' with h1 | h2
          · exact h1
          · rcases hnoedge x.1 x.2 w h2 hadj with hxv' | hwv
            · exact (hxv hxv').elim
            · subst hwv; exact hv1
        right
        exact ⟨⟨w, hw1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hadj⟩
    have hdom_or_not2 : ∀ x : (V₂ : Set V), x.1 ≠ v →
        x ∈ B ∨ ∃ y ∈ B, G₂.Adj x y := fun x hxv => by
      rcases hDom x.1 with hmem | ⟨w, hw, hadj⟩
      · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
      · have hw2 : w ∈ V₂ := by
          have hw' : w ∈ V₁ ∪ V₂ := huniv ▸ Finset.mem_univ w
          rcases Finset.mem_union.mp hw' with h1 | h2
          · rcases hnoedge w h1 x.1 x.2 hadj.symm with hwv | hxv'
            · subst hwv; exact hv2
            · exact (hxv hxv').elim
          · exact h2
        right
        exact ⟨⟨w, hw2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hadj⟩
    have hmA : A.card = (S ∩ V₁).card := Finset.card_bij (fun x _ => x.1)
      (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
      (fun x _ y _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w, (Finset.mem_inter.mp hw).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hw).1⟩, rfl⟩)
    have hmB : B.card = (S ∩ V₂).card := Finset.card_bij (fun x _ => x.1)
      (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, x.2⟩)
      (fun x _ y _ h => Subtype.ext h)
      (fun w hw => ⟨⟨w, (Finset.mem_inter.mp hw).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hw).1⟩, rfl⟩)
    have hunion_S : (S ∩ V₁) ∪ (S ∩ V₂) = S := by
      rw [← Finset.inter_union_distrib_left, huniv, Finset.inter_univ]
    have hinter_S : (S ∩ V₁) ∩ (S ∩ V₂) = if v ∈ S then {v} else ∅ := by
      ext z
      by_cases hvS : v ∈ S
      · simp only [hvS, ↓reduceIte, Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, hz1⟩, ⟨_, hz2⟩⟩
          have : z ∈ V₁ ∩ V₂ := Finset.mem_inter.mpr ⟨hz1, hz2⟩
          rw [hinter, Finset.mem_singleton] at this
          exact this
        · rintro rfl; exact ⟨⟨hvS, hv1⟩, ⟨hvS, hv2⟩⟩
      · simp only [hvS, ↓reduceIte, Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨hzS, hz1⟩ _ hz2
        have : z ∈ V₁ ∩ V₂ := Finset.mem_inter.mpr ⟨hz1, hz2⟩
        rw [hinter, Finset.mem_singleton] at this
        subst this; exact hvS hzS
    have hAB_sum : A.card + B.card = S.card + (if v ∈ S then 1 else 0) := by
      have hci := Finset.card_union_add_card_inter (S ∩ V₁) (S ∩ V₂)
      rw [hunion_S, hinter_S] at hci
      rw [hmA, hmB]
      by_cases hvS : v ∈ S <;> simp [hvS] at hci ⊢ <;> omega
    dsimp only [G₁, G₂] at *
    by_cases hA_dom : G₁.IsDominating (A : Set (V₁ : Set V))
    · have h1 := indepDominationNumber_le_of_isIndepDominating G₁ hIndA hA_dom
      by_cases hB_dom : G₂.IsDominating (B : Set (V₂ : Set V))
      · have h2 := indepDominationNumber_le_of_isIndepDominating G₂ hIndB hB_dom
        dsimp only [G₁, G₂] at h1 h2
        by_cases hvS : v ∈ S <;> simp only [hvS, ↓reduceIte] at hAB_sum <;> omega
      · have hv_not : v ∉ S := fun hvS => hB_dom fun x => by
          by_cases hxv : x.1 = v
          · left; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv ▸ hvS⟩)
          · rcases hdom_or_not2 x hxv with h | ⟨y, hy, hadj⟩
            · exact Or.inl h
            · exact Or.inr ⟨y, hy, hadj⟩
        let B' := insert (⟨v, hv2⟩ : (V₂ : Set V)) B
        have hv_noB : ∀ y ∈ B, ¬ G₂.Adj ⟨v, hv2⟩ y := fun y hy hadj => by
          apply hB_dom
          intro x
          by_cases hxv : x.1 = v
          · have hx_eq : x = ⟨v, hv2⟩ := Subtype.ext hxv
            rw [hx_eq]
            exact Or.inr ⟨y, Finset.mem_coe.mpr hy, hadj⟩
          · rcases hdom_or_not2 x hxv with h | ⟨z, hz, hadjz⟩
            · exact Or.inl h
            · exact Or.inr ⟨z, hz, hadjz⟩
        have hIndB' : G₂.IsIndepSet (B' : Set (V₂ : Set V)) := by
          rw [G₂.isIndepSet_iff]
          intro a ha b hb hab hadj
          simp only [B', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact (hab rfl).elim
          · exact hv_noB b hb hadj
          · exact hv_noB a ha hadj.symm
          · exact (G₂.isIndepSet_iff.mp hIndB) ha hb hab hadj
        have hDomB' : G₂.IsDominating (B' : Set (V₂ : Set V)) := fun x => by
          by_cases hxv : x.1 = v
          · left; have : x = ⟨v, hv2⟩ := Subtype.ext hxv; rw [this]
            exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
          · rcases hdom_or_not2 x hxv with h | ⟨y, hy, hadj⟩
            · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
            · exact Or.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy), hadj⟩
        have h2 := indepDominationNumber_le_of_isIndepDominating G₂ hIndB' hDomB'
        have hB'card : B'.card ≤ B.card + 1 := Finset.card_insert_le _ _
        simp only [hv_not, ↓reduceIte] at hAB_sum
        dsimp only [G₁, G₂] at h1 h2
        omega
    · have hv_not : v ∉ S := fun hvS => hA_dom fun x => by
        by_cases hxv : x.1 = v
        · left; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv ▸ hvS⟩)
        · rcases hdom_or_not1 x hxv with h | ⟨y, hy, hadj⟩
          · exact Or.inl h
          · exact Or.inr ⟨y, hy, hadj⟩
      have hB_dom : G₂.IsDominating (B : Set (V₂ : Set V)) := by
        have hv_adj_B : ∃ w ∈ B, G.Adj v w.1 := by
          rcases hDom v with hvS | ⟨w, hwS, hvw⟩
          · exact (hv_not hvS).elim
          · have hw2 : w ∈ V₂ := by
              have hw' : w ∈ V₁ ∪ V₂ := huniv ▸ Finset.mem_univ w
              rcases Finset.mem_union.mp hw' with h1 | h2
              · exfalso
                apply hA_dom
                intro x
                by_cases hxv : x.1 = v
                · have : x = ⟨v, hv1⟩ := Subtype.ext hxv
                  rw [this]
                  exact Or.inr ⟨⟨w, h1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩), hvw⟩
                · rcases hdom_or_not1 x hxv with h | ⟨y, hy, hadj⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨y, hy, hadj⟩
              · exact h2
            exact ⟨⟨w, hw2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwS⟩, hvw⟩
        obtain ⟨w, hwB, hvw⟩ := hv_adj_B
        intro x
        by_cases hxv : x.1 = v
        · have : x = ⟨v, hv2⟩ := Subtype.ext hxv
          rw [this]
          exact Or.inr ⟨w, Finset.mem_coe.mpr hwB, hvw⟩
        · rcases hdom_or_not2 x hxv with h | ⟨y, hy, hadj⟩
          · exact Or.inl h
          · exact Or.inr ⟨y, hy, hadj⟩
      let A' := insert (⟨v, hv1⟩ : (V₁ : Set V)) A
      have hv_noA : ∀ y ∈ A, ¬ G₁.Adj ⟨v, hv1⟩ y := fun y hy hadj => by
        apply hA_dom
        intro x
        by_cases hxv : x.1 = v
        · have : x = ⟨v, hv1⟩ := Subtype.ext hxv
          rw [this]
          exact Or.inr ⟨y, Finset.mem_coe.mpr hy, hadj⟩
        · rcases hdom_or_not1 x hxv with h | ⟨z, hz, hadjz⟩
          · exact Or.inl h
          · exact Or.inr ⟨z, hz, hadjz⟩
      have hIndA' : G₁.IsIndepSet (A' : Set (V₁ : Set V)) := by
        rw [G₁.isIndepSet_iff]
        intro a ha b hb hab hadj
        simp only [A', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · exact (hab rfl).elim
        · exact hv_noA b hb hadj
        · exact hv_noA a ha hadj.symm
        · exact (G₁.isIndepSet_iff.mp hIndA) ha hb hab hadj
      have hDomA' : G₁.IsDominating (A' : Set (V₁ : Set V)) := fun x => by
        by_cases hxv : x.1 = v
        · left; have : x = ⟨v, hv1⟩ := Subtype.ext hxv; rw [this]
          exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
        · rcases hdom_or_not1 x hxv with h | ⟨y, hy, hadj⟩
          · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h))
          · exact Or.inr ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hy), hadj⟩
      have h1 := indepDominationNumber_le_of_isIndepDominating G₁ hIndA' hDomA'
      have h2 := indepDominationNumber_le_of_isIndepDominating G₂ hIndB hB_dom
      have hA'card : A'.card ≤ A.card + 1 := Finset.card_insert_le _ _
      simp only [hv_not, ↓reduceIte] at hAB_sum
      dsimp only [G₁, G₂] at h1 h2
      omega

end PartitionAndDeletion

section SubcubicBound

lemma degree_induce_of_isolated_closed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hclosed : ∀ u ∈ S, ∀ v, G.Adj u v → v ∈ S) (u : (S : Set V)) :
    (G.induce (S : Set V)).degree u = G.degree u.1 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => w.1)
    (fun w hw => (mem_nb (G := G)).mpr ((mem_nb (G := G.induce (S : Set V))).mp hw))
    (fun a _ b _ h => Subtype.ext h)
    (fun v hv => by
      have hadj : G.Adj u.1 v := mem_nb.mp hv
      have hvS : v ∈ S := hclosed u.1 u.2 v hadj
      exact ⟨⟨v, hvS⟩, (mem_nb (G := G.induce (S : Set V))).mpr hadj, rfl⟩)

private lemma indepDominationNumber_induce_strip_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let iso : Finset V := Finset.univ.filter fun v => G.degree v = 0
    let pos : Finset V := Finset.univ.filter fun v => 0 < G.degree v
    G.indepDominationNumber =
      iso.card + (G.induce (pos : Set V)).indepDominationNumber := by
  intro iso pos
  have hdisj : Disjoint iso pos := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := (Finset.mem_filter.mp hv1).2
    have h2 := (Finset.mem_filter.mp hv2).2
    omega
  have huniv : iso ∪ pos = Finset.univ := by
    ext v
    simp only [iso, pos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Nat.eq_zero_or_pos (G.degree v))
  have hnoedge : ∀ u ∈ iso, ∀ v ∈ pos, ¬ G.Adj u v := by
    intro u hu v _ hadj
    have h0 : G.degree u = 0 := (Finset.mem_filter.mp hu).2
    have hpos : 0 < G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, mem_nb.mpr hadj⟩
    omega
  rw [indepDominationNumber_eq_add_of_partition G iso pos hdisj huniv hnoedge]
  congr 1
  let Giso := G.induce (iso : Set V)
  have hbot : ∀ a b : (iso : Set V), ¬ Giso.Adj a b := fun a b hadj => by
    have h0 : G.degree a.1 = 0 := (Finset.mem_filter.mp a.2).2
    have hpos : 0 < G.degree a.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨b.1, mem_nb.mpr hadj⟩
    omega
  apply le_antisymm
  · refine (indepDominationNumber_le_card Giso).trans ?_
    simp [Fintype.card_coe]
  · obtain ⟨D, hInd, hDom, hcard⟩ := exists_isNIndepDominatingSet_indepDominationNumber Giso
    have huniv_D : D = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      rcases hDom x with hx | ⟨y, _, hadj⟩
      · exact hx
      · exact (hbot x y hadj).elim
    rw [← hcard, huniv_D]
    simp

/-- Strong-induction worker for the subcubic bound (`Δ ≤ 3`): every isolate-free graph
of maximum degree at most `3` satisfies `2 * i(G) ≤ |V|`. -/
private theorem subcubic_indepDominationNumber_aux :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V + G.edgeFinset.card ≤ k →
      (∀ v : V, G.degree v ≤ 3) →
      (∀ v : V, 0 < G.degree v) →
      2 * G.indepDominationNumber ≤ Fintype.card V := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro V _ _ G _ hk hdeg3 hpos
    classical
    by_cases hEmpty : IsEmpty V
    · simp
    have hNe : Nonempty V := not_isEmpty_iff.mp hEmpty
    by_cases hConn : G.Connected
    · -- Connected case: either all degrees ≥ 2, or there exists a degree-1 vertex
      by_cases hHasLeaf : ∃ x : V, G.degree x = 1
      · by_cases hHasGe2 : ∃ w : V, 2 ≤ G.degree w
        · -- Pick vertex `u` with `2 ≤ G.degree u` maximizing number of degree-1 neighbors
          let d1 : V → ℕ := fun u => (G.neighborFinset u |>.filter fun x => G.degree x = 1).card
          let cand : Finset V := Finset.univ.filter fun u => 2 ≤ G.degree u
          have hcand : cand.Nonempty := by
            obtain ⟨w, hw⟩ := hHasGe2
            exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
          obtain ⟨u, hu_mem, hu_max⟩ := Finset.exists_max_image cand d1 hcand
          have hu_deg2 : 2 ≤ G.degree u := (Finset.mem_filter.mp hu_mem).2
          have hu_d1_pos : 1 ≤ d1 u := by
            by_contra h0
            have hu0 : d1 u = 0 := by omega
            have hall0 : ∀ w : V, 2 ≤ G.degree w → d1 w = 0 := fun w hw => by
              have hle := hu_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)
              omega
            obtain ⟨x₀, hx₀⟩ := hHasLeaf
            obtain ⟨y₀, hy₀⟩ : ∃ y₀ : V, G.Adj x₀ y₀ := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx₀
              obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x₀).card)
              exact ⟨y₀, mem_nb.mp hy₀⟩
            have hy₀_deg : G.degree y₀ = 1 := by
              by_contra hne
              have hy2 : 2 ≤ G.degree y₀ := by
                have := hpos y₀; omega
              have hd1y : 0 < d1 y₀ := Finset.card_pos.mpr ⟨x₀,
                Finset.mem_filter.mpr ⟨mem_nb.mpr hy₀.symm, hx₀⟩⟩
              have := hall0 y₀ hy2
              omega
            obtain ⟨w₀, hw₀⟩ := hHasGe2
            obtain ⟨p⟩ := hConn.preconnected x₀ w₀
            have hstay : ∀ {a b : V} (q : G.Walk a b),
                (a = x₀ ∨ a = y₀) → (b = x₀ ∨ b = y₀) := by
              intro a b q
              induction q with
              | nil => exact fun h => h
              | @cons a b c hab q ihq =>
                intro ha
                apply ihq
                rcases ha with hax | hay
                · right
                  rw [hax] at hab
                  have hnb1 : b ∈ G.neighborFinset x₀ := mem_nb.mpr hab
                  have hnb2 : y₀ ∈ G.neighborFinset x₀ := mem_nb.mpr hy₀
                  have hc1 : (G.neighborFinset x₀).card = 1 := by
                    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hx₀
                  obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hc1
                  rw [hz0] at hnb1 hnb2
                  simp only [Finset.mem_singleton] at hnb1 hnb2
                  exact hnb1.trans hnb2.symm
                · left
                  rw [hay] at hab
                  have hnb1 : b ∈ G.neighborFinset y₀ := mem_nb.mpr hab
                  have hnb2 : x₀ ∈ G.neighborFinset y₀ := mem_nb.mpr hy₀.symm
                  have hc1 : (G.neighborFinset y₀).card = 1 := by
                    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hy₀_deg
                  obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hc1
                  rw [hz0] at hnb1 hnb2
                  simp only [Finset.mem_singleton] at hnb1 hnb2
                  exact hnb1.trans hnb2.symm
            rcases hstay p (Or.inl rfl) with rfl | rfl <;> omega
          -- Now consider `H = G - N[u]`
          let S_H : Set V := {z : V | z ≠ u ∧ ¬ G.Adj u z}
          let H := G.induce S_H
          let isoH : Finset S_H := Finset.univ.filter fun z => H.degree z = 0
          let posH : Finset S_H := Finset.univ.filter fun z => 0 < H.degree z
          let Hpos := H.induce (posH : Set S_H)
          have hcard_S_H : Fintype.card S_H + (1 + G.degree u) = Fintype.card V := by
            let Nu : Finset V := insert u (G.neighborFinset u)
            have hNu_card : Nu.card = 1 + G.degree u := by
              rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
                SimpleGraph.card_neighborFinset_eq_degree]
              omega
            have hSH_card : Fintype.card S_H = (Finset.univ \ Nu).card := by
              rw [← Finset.card_univ]
              refine Finset.card_bij (fun z _ => z.1)
                (fun z _ => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
                  simp [Nu, G.mem_neighborFinset, z.2.1, z.2.2]⟩)
                (fun a _ b _ h => Subtype.ext h)
                (fun v hv => by
                  have hnv := (Finset.mem_sdiff.mp hv).2
                  simp only [Nu, Finset.mem_insert, G.mem_neighborFinset, not_or] at hnv
                  exact ⟨⟨v, hnv.1, hnv.2⟩, Finset.mem_univ _, rfl⟩)
            have hsub : Nu ⊆ Finset.univ := Finset.subset_univ _
            have hadd := Finset.card_sdiff_add_card_eq_card hsub
            rw [Finset.card_univ] at hadd
            omega
          have hIH_Hpos : 2 * Hpos.indepDominationNumber ≤ Fintype.card (posH : Set S_H) := by
            let φ : Hpos →g G :=
              { toFun := fun z => z.1.1
                map_rel' := fun hadj => hadj }
            have hφ_inj : Function.Injective φ := fun a b h => Subtype.ext (Subtype.ext h)
            have hlt_v : Fintype.card (posH : Set S_H) < Fintype.card V := by
              have hle : Fintype.card (posH : Set S_H) ≤ Fintype.card S_H := by
                simpa using Finset.card_le_univ posH
              omega
            have hle_e : Hpos.edgeFinset.card ≤ G.edgeFinset.card := by
              let f : Sym2 (posH : Set S_H) → Sym2 V := Sym2.map φ
              have hf_inj : Function.Injective f := Sym2.map.injective hφ_inj
              refine Finset.card_le_card_of_injOn f (fun e he => ?_) (fun a _ b _ h => hf_inj h)
              rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
              induction e using Sym2.ind with
              | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (show G.Adj (φ a) (φ b) from he)
            have hdeg3' : ∀ z : (posH : Set S_H), Hpos.degree z ≤ 3 := fun z => by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              calc (Hpos.neighborFinset z).card
                  ≤ (G.neighborFinset z.1.1).card :=
                    Finset.card_le_card_of_injOn (fun w : (posH : Set S_H) => w.1.1)
                      (fun w hw => (mem_nb (G := G)).mpr
                        (show G.Adj z.1.1 w.1.1 from (mem_nb (G := Hpos)).mp hw))
                      (fun a _ b _ h => Subtype.ext (Subtype.ext h))
                _ ≤ 3 := by
                    rw [SimpleGraph.card_neighborFinset_eq_degree]
                    exact hdeg3 z.1.1
            have hpos' : ∀ z : (posH : Set S_H), 0 < Hpos.degree z := fun z => by
              have hz_pos : 0 < H.degree z.1 := (Finset.mem_filter.mp z.2).2
              rw [← SimpleGraph.card_neighborFinset_eq_degree] at hz_pos ⊢
              obtain ⟨w, hw⟩ := Finset.card_pos.mp hz_pos
              have hw_adj : H.Adj z.1 w := mem_nb.mp hw
              have hw_deg : 0 < H.degree w := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                exact Finset.card_pos.mpr ⟨z.1, mem_nb.mpr hw_adj.symm⟩
              have hw_mem : w ∈ posH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_deg⟩
              exact Finset.card_pos.mpr ⟨⟨w, hw_mem⟩, mem_nb.mpr hw_adj⟩
            refine ih (Fintype.card (posH : Set S_H) + Hpos.edgeFinset.card) (by omega) Hpos
              (le_refl _) hdeg3' hpos'
          have hH_split := indepDominationNumber_induce_strip_isolated H
          have hcard_iso_pos : isoH.card + Fintype.card (posH : Set S_H) = Fintype.card S_H := by
            have hdisj : Disjoint isoH posH := by
              rw [Finset.disjoint_left]
              intro z hz1 hz2
              have h1 := (Finset.mem_filter.mp hz1).2
              have h2 := (Finset.mem_filter.mp hz2).2
              omega
            have huniv : isoH ∪ posH = Finset.univ := by
              ext z
              simp only [isoH, posH, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              exact iff_true_intro (Nat.eq_zero_or_pos (H.degree z))
            have hpc : Fintype.card (posH : Set S_H) = posH.card := Fintype.card_coe posH
            rw [hpc, ← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
          have hG_from_iso : isoH.card ≤ G.degree u - 1 →
              2 * G.indepDominationNumber ≤ Fintype.card V := fun hiso => by
            have h1 := indepDominationNumber_le_induce_compl_closedNbr_add_one G u
            change G.indepDominationNumber ≤ H.indepDominationNumber + 1 at h1
            change H.indepDominationNumber = isoH.card + Hpos.indepDominationNumber at hH_split
            omega
          -- Analyze `isoH`: every isolated vertex `z` in `H` has all G-neighbors in `N_G(u)`
          have hz_nbr_in_Nu : ∀ z : S_H, z ∈ isoH → ∀ y : V, G.Adj z.1 y → G.Adj u y := by
            intro z hz y hzy
            have hz0 : H.degree z = 0 := (Finset.mem_filter.mp hz).2
            by_contra hny
            have hyu : y ≠ u := fun h => by
              subst h
              exact z.2.2 hzy.symm
            have hyS : y ∈ S_H := ⟨hyu, hny⟩
            have hy_mem : (⟨y, hyS⟩ : S_H) ∈ H.neighborFinset z :=
              mem_nb.mpr hzy
            rw [← SimpleGraph.card_neighborFinset_eq_degree] at hz0
            rw [Finset.card_eq_zero.mp hz0] at hy_mem
            simp at hy_mem
          have hz_not_adj_leaf : ∀ z : S_H, z ∈ isoH → ∀ x : V,
              G.Adj u x → G.degree x = 1 → ¬ G.Adj z.1 x := by
            intro z hz x hux hx1 hzx
            have hnb1 : u ∈ G.neighborFinset x := mem_nb.mpr hux.symm
            have hnb2 : z.1 ∈ G.neighborFinset x := mem_nb.mpr hzx.symm
            rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx1
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hx1
            rw [ha] at hnb1 hnb2
            simp only [Finset.mem_singleton] at hnb1 hnb2
            exact z.2.1 (hnb2.trans hnb1.symm)
          -- Split by `G.degree u = 2` vs `G.degree u = 3`
          have hu_le3 : G.degree u ≤ 3 := hdeg3 u
          rcases (by omega : G.degree u = 2 ∨ G.degree u = 3) with hu2 | hu3
          · -- `deg(u) = 2`: `u` has 1 leaf `x` and 1 vertex `y`.
            -- Wait: could `d1 u = 2` (both leaves)? Then `isoH = ∅`!
            by_cases hd2 : d1 u = 2
            · apply hG_from_iso
              have hiso_empty : isoH = ∅ := by
                ext z
                simp only [Finset.notMem_empty, iff_false]
                intro hz
                obtain ⟨y, hy⟩ : ∃ y, G.Adj z.1 y := by
                  have hdz := hpos z.1
                  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdz
                  obtain ⟨y, hy⟩ := Finset.card_pos.mp hdz
                  exact ⟨y, mem_nb.mp hy⟩
                have huy : G.Adj u y := hz_nbr_in_Nu z hz y hy
                have hleaves_sub :
                    (G.neighborFinset u |>.filter fun x => G.degree x = 1) ⊆ G.neighborFinset u :=
                  Finset.filter_subset _ _
                have hcard_u : (G.neighborFinset u).card = 2 := by
                  simpa [SimpleGraph.card_neighborFinset_eq_degree] using hu2
                have hleaves_eq :
                    (G.neighborFinset u |>.filter fun x => G.degree x = 1) = G.neighborFinset u :=
                  Finset.eq_of_subset_of_card_le hleaves_sub (by rw [hcard_u]; exact hd2.ge)
                have hy_leaf : G.degree y = 1 := by
                  have hymem := mem_nb.mpr huy
                  rw [← hleaves_eq] at hymem
                  exact (Finset.mem_filter.mp hymem).2
                exact hz_not_adj_leaf z hz y huy hy_leaf hy
              simp [hiso_empty]
            · -- `d1 u = 1`: unique non-leaf `y` in `N(u)`
              apply hG_from_iso
              have hex_leaf : ∃ x ∈ G.neighborFinset u, G.degree x = 1 := by
                have hc : 0 < (G.neighborFinset u |>.filter fun x => G.degree x = 1).card := by
                  dsimp [d1] at hu_d1_pos; omega
                obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
                exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
              obtain ⟨x, hxu_mem, hx1⟩ := hex_leaf
              have hcard_er : (G.neighborFinset u |>.erase x).card = 1 := by
                rw [Finset.card_erase_of_mem hxu_mem, SimpleGraph.card_neighborFinset_eq_degree, hu2]
              obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard_er
              have hyu_mem : y ∈ G.neighborFinset u :=
                Finset.erase_subset x _ (hy_eq ▸ Finset.mem_singleton_self y)
              have hxy : y ≠ x := (Finset.mem_erase.mp (hy_eq ▸ Finset.mem_singleton_self y)).1
              have hy_ge2 : 2 ≤ G.degree y := by
                by_contra hlt
                have hy1 : G.degree y = 1 := by have := hpos y; omega
                have hsub : {x, y} ⊆ (G.neighborFinset u).filter fun z => G.degree z = 1 := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl
                  · exact Finset.mem_filter.mpr ⟨hxu_mem, hx1⟩
                  · exact Finset.mem_filter.mpr ⟨hyu_mem, hy1⟩
                have hc2 := Finset.card_le_card hsub
                rw [Finset.card_pair hxy.symm] at hc2
                have hc_le : d1 u ≤ (G.neighborFinset u).card := Finset.card_le_card (Finset.filter_subset _ _)
                rw [SimpleGraph.card_neighborFinset_eq_degree, hu2] at hc_le
                exact hd2 (by dsimp [d1] at hc2 hc_le ⊢; omega)
              have hiso_sub : isoH.image Subtype.val ⊆
                  (G.neighborFinset y |>.filter fun z => G.degree z = 1) := by
                intro z hz
                simp only [Finset.mem_image] at hz
                obtain ⟨z', hz', rfl⟩ := hz
                have hzy : G.Adj z'.1 y := by
                  obtain ⟨w, hzw⟩ : ∃ w, G.Adj z'.1 w := by
                    have hdz := hpos z'.1
                    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdz
                    obtain ⟨w, hw⟩ := Finset.card_pos.mp hdz
                    exact ⟨w, mem_nb.mp hw⟩
                  have huw := hz_nbr_in_Nu z' hz' w hzw
                  have hw_er : w ∈ (G.neighborFinset u).erase x := by
                    refine Finset.mem_erase.mpr ⟨?_, mem_nb.mpr huw⟩
                    intro hwx; rw [hwx] at hzw
                    exact hz_not_adj_leaf z' hz' x (mem_nb.mp hxu_mem) hx1 hzw
                  rw [hy_eq, Finset.mem_singleton] at hw_er
                  rwa [hw_er] at hzw
                have hz_deg1 : G.degree z'.1 = 1 := by
                  have hz_sub : G.neighborFinset z'.1 ⊆ {y} := by
                    intro w hw
                    rw [mem_nb] at hw
                    have huw := hz_nbr_in_Nu z' hz' w hw
                    have hw_er : w ∈ (G.neighborFinset u).erase x := by
                      refine Finset.mem_erase.mpr ⟨?_, mem_nb.mpr huw⟩
                      intro hwx; rw [hwx] at hw
                      exact hz_not_adj_leaf z' hz' x (mem_nb.mp hxu_mem) hx1 hw
                    rwa [hy_eq] at hw_er
                  have hc1 := Finset.card_le_card hz_sub
                  rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at hc1
                  have := hpos z'.1; omega
                exact Finset.mem_filter.mpr ⟨mem_nb.mpr hzy.symm, hz_deg1⟩
              have hcard_iso : isoH.card ≤ d1 y := by
                have hinj := Finset.card_image_of_injective isoH Subtype.val_injective
                rw [← hinj]
                exact Finset.card_le_card hiso_sub
              have hy_max := hu_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_ge2⟩)
              have hd1u_eq : d1 u = 1 := by
                have hc_le : d1 u ≤ (G.neighborFinset u).card := Finset.card_le_card (Finset.filter_subset _ _)
                rw [SimpleGraph.card_neighborFinset_eq_degree, hu2] at hc_le
                dsimp [d1] at hd2 hu_d1_pos hc_le ⊢
                omega
              omega
          · -- `deg(u) = 3`
            by_cases hiso_le2 : isoH.card ≤ 2
            · exact hG_from_iso (by omega)
            · -- `3 ≤ isoH.card`! Thus `d1 u` must be `< 2` (so `d1 u = 1`)
              have hd1u_eq1 : d1 u = 1 := by
                by_contra hne1
                have hd2_ge : 2 ≤ d1 u := by omega
                let L := G.neighborFinset u |>.filter fun x => G.degree x = 1
                obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ : ∃ x₁ ∈ L, ∃ x₂ ∈ L, x₁ ≠ x₂ := by
                  have hc : 1 < L.card := hd2_ge
                  exact Finset.one_lt_card.mp hc
                by_cases hd3 : d1 u = 3
                · have hsub : L = G.neighborFinset u := Finset.eq_of_subset_of_card_le
                    (Finset.filter_subset _ _) (by
                      rw [SimpleGraph.card_neighborFinset_eq_degree, hu3]; exact hd3.ge)
                  have hiso0 : isoH = ∅ := by
                    ext z
                    simp only [Finset.notMem_empty, iff_false]
                    intro hz
                    obtain ⟨w, hzw⟩ : ∃ w, G.Adj z.1 w := by
                      have hdz := hpos z.1
                      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdz
                      obtain ⟨w, hw⟩ := Finset.card_pos.mp hdz
                      exact ⟨w, mem_nb.mp hw⟩
                    have huw := hz_nbr_in_Nu z hz w hzw
                    have hwL : w ∈ L := hsub ▸ mem_nb.mpr huw
                    exact hz_not_adj_leaf z hz w huw (Finset.mem_filter.mp hwL).2 hzw
                  simp [hiso0] at hiso_le2
                · have hc_u : (G.neighborFinset u).card = 3 := by
                    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hu3
                  have hrest : (G.neighborFinset u \ L).card = 1 := by
                    have := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => G.degree x = 1) (G.neighborFinset u))
                    dsimp [L, d1] at *; omega
                  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hrest
                  have huy_mem : y ∈ G.neighborFinset u :=
                    Finset.sdiff_subset (hy_eq ▸ Finset.mem_singleton_self y)
                  have hiso_sub_y : isoH.image Subtype.val ⊆ (G.neighborFinset y |>.erase u) := by
                    intro z hz
                    simp only [Finset.mem_image] at hz
                    obtain ⟨z', hz', rfl⟩ := hz
                    have hzy : G.Adj z'.1 y := by
                      obtain ⟨w, hzw⟩ : ∃ w, G.Adj z'.1 w := by
                        have hdz := hpos z'.1
                        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdz
                        obtain ⟨w, hw⟩ := Finset.card_pos.mp hdz
                        exact ⟨w, mem_nb.mp hw⟩
                      have huw := hz_nbr_in_Nu z' hz' w hzw
                      have hws : w ∈ G.neighborFinset u \ L := by
                        refine Finset.mem_sdiff.mpr ⟨mem_nb.mpr huw, fun hwL => ?_⟩
                        exact hz_not_adj_leaf z' hz' w huw (Finset.mem_filter.mp hwL).2 hzw
                      rw [hy_eq, Finset.mem_singleton] at hws
                      rwa [hws] at hzw
                    exact Finset.mem_erase.mpr ⟨z'.2.1, mem_nb.mpr hzy.symm⟩
                  have hc_iso : isoH.card ≤ (G.neighborFinset y |>.erase u).card := by
                    rw [← Finset.card_image_of_injective isoH Subtype.val_injective]
                    exact Finset.card_le_card hiso_sub_y
                  have hc_yer : (G.neighborFinset y |>.erase u).card ≤ 2 := by
                    have hum : u ∈ G.neighborFinset y :=
                      mem_nb.mpr (mem_nb.mp huy_mem).symm
                    rw [Finset.card_erase_of_mem hum, SimpleGraph.card_neighborFinset_eq_degree]
                    have := hdeg3 y; omega
                  omega
              -- Now `d1 u = 1` and `deg(u) = 3` and `3 ≤ isoH.card`!
              let L := G.neighborFinset u |>.filter fun x => G.degree x = 1
              have hL1 : L.card = 1 := hd1u_eq1
              obtain ⟨x, hxL⟩ := Finset.card_eq_one.mp hL1
              have hxL_mem : x ∈ L := by rw [hxL]; simp
              have hxu_mem : x ∈ G.neighborFinset u := Finset.filter_subset _ _ hxL_mem
              have hx1 : G.degree x = 1 := (Finset.mem_filter.mp hxL_mem).2
              have hrest : (G.neighborFinset u |>.erase x).card = 2 := by
                rw [Finset.card_erase_of_mem hxu_mem, SimpleGraph.card_neighborFinset_eq_degree, hu3]
              obtain ⟨y₁, y₂, hy12, hy_eq⟩ := Finset.card_eq_two.mp hrest
              have hy₁u : G.Adj u y₁ := mem_nb.mp
                (Finset.erase_subset _ _ (hy_eq ▸ Finset.mem_insert_self _ _))
              have hy₂u : G.Adj u y₂ := mem_nb.mp
                (Finset.erase_subset _ _ (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              have hy₁_ge2 : 2 ≤ G.degree y₁ := by
                by_contra hlt
                have hy1d : G.degree y₁ = 1 := by have := hpos y₁; omega
                have hy1L : y₁ ∈ L := Finset.mem_filter.mpr ⟨mem_nb.mpr hy₁u, hy1d⟩
                rw [hxL, Finset.mem_singleton] at hy1L
                have hne : y₁ ≠ x := (Finset.mem_erase.mp (hy_eq ▸ Finset.mem_insert_self _ _)).1
                exact hne hy1L
              have hy₂_ge2 : 2 ≤ G.degree y₂ := by
                by_contra hlt
                have hy2d : G.degree y₂ = 1 := by have := hpos y₂; omega
                have hy2L : y₂ ∈ L := Finset.mem_filter.mpr ⟨mem_nb.mpr hy₂u, hy2d⟩
                rw [hxL, Finset.mem_singleton] at hy2L
                have hne : y₂ ≠ x := (Finset.mem_erase.mp
                  (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
                exact hne hy2L
              have hd1y1 : d1 y₁ ≤ 1 := by
                have := hu_max y₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₁_ge2⟩); omega
              have hd1y2 : d1 y₂ ≤ 1 := by
                have := hu_max y₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₂_ge2⟩); omega
              -- Partition `isoH` by adjacency to `y₁` and `y₂`
              let A₁ := isoH.filter fun z => G.Adj z.1 y₁ ∧ ¬ G.Adj z.1 y₂
              let A₂ := isoH.filter fun z => ¬ G.Adj z.1 y₁ ∧ G.Adj z.1 y₂
              let B  := isoH.filter fun z => G.Adj z.1 y₁ ∧ G.Adj z.1 y₂
              have hiso_nbr : ∀ z ∈ isoH, G.Adj z.1 y₁ ∨ G.Adj z.1 y₂ := fun z hz => by
                obtain ⟨w, hzw⟩ : ∃ w, G.Adj z.1 w := by
                  have hdz := hpos z.1
                  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdz
                  obtain ⟨w, hw⟩ := Finset.card_pos.mp hdz
                  exact ⟨w, mem_nb.mp hw⟩
                have huw := hz_nbr_in_Nu z hz w hzw
                have hwer : w ∈ (G.neighborFinset u).erase x := by
                  refine Finset.mem_erase.mpr ⟨?_, mem_nb.mpr huw⟩
                  intro hwx; rw [hwx] at hzw
                  exact hz_not_adj_leaf z hz x (mem_nb.mp hxu_mem) hx1 hzw
                rw [hy_eq] at hwer
                simp only [Finset.mem_insert, Finset.mem_singleton] at hwer
                rcases hwer with rfl | rfl <;> [exact Or.inl hzw; exact Or.inr hzw]
              have hiso_card_eq : isoH.card = A₁.card + A₂.card + B.card := by
                have hpart1 : isoH = A₁ ∪ (A₂ ∪ B) := by
                  ext z
                  simp only [A₁, A₂, B, Finset.mem_union, Finset.mem_filter]
                  constructor
                  · intro hz
                    rcases hiso_nbr z hz with h1 | h2
                    · by_cases h2' : G.Adj z.1 y₂
                      · right; right; exact ⟨hz, h1, h2'⟩
                      · left; exact ⟨hz, h1, h2'⟩
                    · by_cases h1' : G.Adj z.1 y₁
                      · right; right; exact ⟨hz, h1', h2⟩
                      · right; left; exact ⟨hz, h1', h2⟩
                  · rintro (⟨hz, _⟩ | ⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
                have hd12 : Disjoint A₁ (A₂ ∪ B) := by
                  rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  have ha := (Finset.mem_filter.mp hz1).2
                  simp only [A₂, B, Finset.mem_union, Finset.mem_filter] at hz2
                  rcases hz2 with ⟨_, h1, _⟩ | ⟨_, _, h2⟩
                  · exact h1 ha.1
                  · exact ha.2 h2
                have hd2b : Disjoint A₂ B := by
                  rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  exact (Finset.mem_filter.mp hz1).2.1 (Finset.mem_filter.mp hz2).2.1
                rw [hpart1, Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd2b]
                omega
              have hA1_deg : ∀ z ∈ A₁, G.degree z.1 = 1 := fun z hz => by
                have hzm := (Finset.mem_filter.mp hz).1
                have hzadj := (Finset.mem_filter.mp hz).2
                have hzsub : G.neighborFinset z.1 ⊆ {y₁} := by
                  intro w hw
                  rw [G.mem_neighborFinset] at hw
                  have huw := hz_nbr_in_Nu z hzm w hw
                  have hwer : w ∈ (G.neighborFinset u).erase x := by
                    refine Finset.mem_erase.mpr ⟨?_, mem_nb.mpr huw⟩
                    intro hwx; rw [hwx] at hw
                    exact hz_not_adj_leaf z hzm x (mem_nb.mp hxu_mem) hx1 hw
                  rw [hy_eq] at hwer
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hwer
                  rcases hwer with rfl | rfl
                  · exact Finset.mem_singleton_self _
                  · exact (hzadj.2 hw).elim
                have hc1 := Finset.card_le_card hzsub
                rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at hc1
                have := hpos z.1; omega
              have hA2_deg : ∀ z ∈ A₂, G.degree z.1 = 1 := fun z hz => by
                have hzm := (Finset.mem_filter.mp hz).1
                have hzadj := (Finset.mem_filter.mp hz).2
                have hzsub : G.neighborFinset z.1 ⊆ {y₂} := by
                  intro w hw
                  rw [G.mem_neighborFinset] at hw
                  have huw := hz_nbr_in_Nu z hzm w hw
                  have hwer : w ∈ (G.neighborFinset u).erase x := by
                    refine Finset.mem_erase.mpr ⟨?_, mem_nb.mpr huw⟩
                    intro hwx; rw [hwx] at hw
                    exact hz_not_adj_leaf z hzm x (mem_nb.mp hxu_mem) hx1 hw
                  rw [hy_eq] at hwer
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hwer
                  rcases hwer with rfl | rfl
                  · exact (hzadj.1 hw).elim
                  · exact Finset.mem_singleton_self _
                have hc1 := Finset.card_le_card hzsub
                rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree] at hc1
                have := hpos z.1; omega
              have hA1_le : A₁.card ≤ 1 := by
                have hsub : A₁.image Subtype.val ⊆
                    (G.neighborFinset y₁ |>.filter fun z => G.degree z = 1) := by
                  intro w hw
                  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
                  exact Finset.mem_filter.mpr
                    ⟨mem_nb.mpr (Finset.mem_filter.mp hz).2.1.symm, hA1_deg z hz⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_image_of_injective A₁ Subtype.val_injective] at hc
                dsimp [d1] at hd1y1; omega
              have hA2_le : A₂.card ≤ 1 := by
                have hsub : A₂.image Subtype.val ⊆
                    (G.neighborFinset y₂ |>.filter fun z => G.degree z = 1) := by
                  intro w hw
                  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
                  exact Finset.mem_filter.mpr
                    ⟨mem_nb.mpr (Finset.mem_filter.mp hz).2.2.symm, hA2_deg z hz⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_image_of_injective A₂ Subtype.val_injective] at hc
                dsimp [d1] at hd1y2; omega
              have hA1B_le : A₁.card + B.card ≤ 2 := by
                have hdisj : Disjoint A₁ B := by
                  rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  exact (Finset.mem_filter.mp hz1).2.2 (Finset.mem_filter.mp hz2).2.2
                have hsub : (A₁ ∪ B).image Subtype.val ⊆ (G.neighborFinset y₁ |>.erase u) := by
                  intro w hw
                  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
                  have hadj1 : G.Adj z.1 y₁ := by
                    rcases Finset.mem_union.mp hz with hz1 | hz2
                    · exact (Finset.mem_filter.mp hz1).2.1
                    · exact (Finset.mem_filter.mp hz2).2.1
                  exact Finset.mem_erase.mpr ⟨z.2.1, mem_nb.mpr hadj1.symm⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_image_of_injective _ Subtype.val_injective,
                  Finset.card_union_of_disjoint hdisj] at hc
                have hner : (G.neighborFinset y₁ |>.erase u).card ≤ 2 := by
                  rw [Finset.card_erase_of_mem (mem_nb.mpr hy₁u.symm),
                    SimpleGraph.card_neighborFinset_eq_degree]
                  have := hdeg3 y₁; omega
                omega
              have hA2B_le : A₂.card + B.card ≤ 2 := by
                have hdisj : Disjoint A₂ B := by
                  rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  exact (Finset.mem_filter.mp hz1).2.1 (Finset.mem_filter.mp hz2).2.1
                have hsub : (A₂ ∪ B).image Subtype.val ⊆ (G.neighborFinset y₂ |>.erase u) := by
                  intro w hw
                  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
                  have hadj2 : G.Adj z.1 y₂ := by
                    rcases Finset.mem_union.mp hz with hz1 | hz2
                    · exact (Finset.mem_filter.mp hz1).2.2
                    · exact (Finset.mem_filter.mp hz2).2.2
                  exact Finset.mem_erase.mpr ⟨z.2.1, mem_nb.mpr hadj2.symm⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_image_of_injective _ Subtype.val_injective,
                  Finset.card_union_of_disjoint hdisj] at hc
                have hner : (G.neighborFinset y₂ |>.erase u).card ≤ 2 := by
                  rw [Finset.card_erase_of_mem (mem_nb.mpr hy₂u.symm),
                    SimpleGraph.card_neighborFinset_eq_degree]
                  have := hdeg3 y₂; omega
                omega
              -- The unique remaining case: `A₁.card = 1 ∧ A₂.card = 1 ∧ B.card = 1`
              have hA1_eq : A₁.card = 1 := by omega
              have hA2_eq : A₂.card = 1 := by omega
              have hB_eq : B.card = 1 := by omega
              obtain ⟨l₁, hl₁⟩ := Finset.card_eq_one.mp hA1_eq
              obtain ⟨l₂, hl₂⟩ := Finset.card_eq_one.mp hA2_eq
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hB_eq
              have hl₁_mem : l₁ ∈ A₁ := hl₁ ▸ Finset.mem_singleton_self l₁
              have hl₂_mem : l₂ ∈ A₂ := hl₂ ▸ Finset.mem_singleton_self l₂
              have hz_mem : z ∈ B := hz ▸ Finset.mem_singleton_self z
              have hl₁_d1 := hA1_deg l₁ hl₁_mem
              have hl₂_d1 := hA2_deg l₂ hl₂_mem
              have hl₁_y1 : G.Adj l₁.1 y₁ := (Finset.mem_filter.mp hl₁_mem).2.1
              have hl₂_y2 : G.Adj l₂.1 y₂ := (Finset.mem_filter.mp hl₂_mem).2.2
              have hz_y1 : G.Adj z.1 y₁ := (Finset.mem_filter.mp hz_mem).2.1
              have hz_y2 : G.Adj z.1 y₂ := (Finset.mem_filter.mp hz_mem).2.2
              -- `W := {u, x, y₁, y₂, l₁.1, l₂.1, z.1}` is closed under `G`-adjacency
              have hy₁_nbrs : G.neighborFinset y₁ = {u, l₁.1, z.1} := by
                have hsub : {u, l₁.1, z.1} ⊆ G.neighborFinset y₁ := by
                  intro w hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact mem_nb.mpr hy₁u.symm
                  · exact mem_nb.mpr hl₁_y1.symm
                  · exact mem_nb.mpr hz_y1.symm
                have hne_ul1 : u ≠ l₁.1 := l₁.2.1.symm
                have hne_uz : u ≠ z.1 := z.2.1.symm
                have hne_l1z : l₁.1 ≠ z.1 := fun h => by
                  have := (Finset.mem_filter.mp hl₁_mem).2.2
                  rw [h] at this
                  exact this hz_y2
                have hc3 : ({u, l₁.1, z.1} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair hne_l1z]
                  simp [hne_ul1, hne_uz]
                exact (Finset.eq_of_subset_of_card_le hsub (by
                  rw [hc3, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg3 y₁)).symm
              have hy₂_nbrs : G.neighborFinset y₂ = {u, l₂.1, z.1} := by
                have hsub : {u, l₂.1, z.1} ⊆ G.neighborFinset y₂ := by
                  intro w hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact mem_nb.mpr hy₂u.symm
                  · exact mem_nb.mpr hl₂_y2.symm
                  · exact mem_nb.mpr hz_y2.symm
                have hne_ul2 : u ≠ l₂.1 := l₂.2.1.symm
                have hne_uz : u ≠ z.1 := z.2.1.symm
                have hne_l2z : l₂.1 ≠ z.1 := fun h => by
                  have := (Finset.mem_filter.mp hl₂_mem).2.1
                  rw [h] at this
                  exact this hz_y1
                have hc3 : ({u, l₂.1, z.1} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair hne_l2z]
                  simp [hne_ul2, hne_uz]
                exact (Finset.eq_of_subset_of_card_le hsub (by
                  rw [hc3, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg3 y₂)).symm
              have hu_nbrs : G.neighborFinset u = {x, y₁, y₂} := by
                have hsub : {x, y₁, y₂} ⊆ G.neighborFinset u := by
                  intro w hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl | rfl
                  · exact hxu_mem
                  · exact mem_nb.mpr hy₁u
                  · exact mem_nb.mpr hy₂u
                have hne_xy1 : x ≠ y₁ :=
                  (Finset.mem_erase.mp (hy_eq ▸ Finset.mem_insert_self _ _)).1.symm
                have hne_xy2 : x ≠ y₂ :=
                  (Finset.mem_erase.mp (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1.symm
                have hc3 : ({x, y₁, y₂} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair hy12]
                  simp [hne_xy1, hne_xy2]
                exact (Finset.eq_of_subset_of_card_le hsub (by
                  rw [hc3, SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg3 u)).symm
              let W : Finset V := {u, x, y₁, y₂, l₁.1, l₂.1, z.1}
              have hx_nbrs : G.neighborFinset x = {u} := by
                have hsub : {u} ⊆ G.neighborFinset x := by
                  intro w hw
                  simp only [Finset.mem_singleton] at hw; subst hw
                  exact mem_nb.mpr (mem_nb.mp hxu_mem).symm
                exact (Finset.eq_of_subset_of_card_le hsub (by
                  rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree]; omega)).symm
              have hl1_nbrs : G.neighborFinset l₁.1 = {y₁} := by
                have hsub : {y₁} ⊆ G.neighborFinset l₁.1 := by
                  intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
                  exact mem_nb.mpr hl₁_y1
                exact (Finset.eq_of_subset_of_card_le hsub (by
                  rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree]; omega)).symm
              have hl2_nbrs : G.neighborFinset l₂.1 = {y₂} := by
                have hsub : {y₂} ⊆ G.neighborFinset l₂.1 := by
                  intro w hw; simp only [Finset.mem_singleton] at hw; subst hw
                  exact mem_nb.mpr hl₂_y2
                exact (Finset.eq_of_subset_of_card_le hsub (by
                  rw [Finset.card_singleton, SimpleGraph.card_neighborFinset_eq_degree]; omega)).symm
              have hz_nbrs : G.neighborFinset z.1 = {y₁, y₂} := by
                ext w
                rw [G.mem_neighborFinset]
                constructor
                · intro hzw
                  have huw := hz_nbr_in_Nu z (Finset.mem_filter.mp hz_mem).1 w hzw
                  have hwer : w ∈ (G.neighborFinset u).erase x := by
                    refine Finset.mem_erase.mpr ⟨?_, mem_nb.mpr huw⟩
                    intro hwx; rw [hwx] at hzw
                    exact hz_not_adj_leaf z (Finset.mem_filter.mp hz_mem).1 x
                      (mem_nb.mp hxu_mem) hx1 hzw
                  rw [hy_eq] at hwer
                  exact hwer
                · intro hw
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                  rcases hw with rfl | rfl <;> assumption
              have hW_closed : ∀ a ∈ W, ∀ b : V, G.Adj a b → b ∈ W := by
                intro a ha b hab
                have hb_mem : b ∈ G.neighborFinset a := mem_nb.mpr hab
                simp only [W, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
                rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · rw [hu_nbrs] at hb_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
                  rcases hb_mem with rfl | rfl | rfl <;> simp
                · rw [hx_nbrs] at hb_mem; simp only [Finset.mem_singleton] at hb_mem
                  subst hb_mem; simp
                · rw [hy₁_nbrs] at hb_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
                  rcases hb_mem with rfl | rfl | rfl <;> simp
                · rw [hy₂_nbrs] at hb_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
                  rcases hb_mem with rfl | rfl | rfl <;> simp
                · rw [hl1_nbrs] at hb_mem; simp only [Finset.mem_singleton] at hb_mem
                  subst hb_mem; simp
                · rw [hl2_nbrs] at hb_mem; simp only [Finset.mem_singleton] at hb_mem
                  subst hb_mem; simp
                · rw [hz_nbrs] at hb_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem
                  rcases hb_mem with rfl | rfl <;> simp
              have hW_univ : W = Finset.univ := by
                ext w
                simp only [Finset.mem_univ, iff_true]
                obtain ⟨p⟩ := hConn.preconnected u w
                have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ W → b ∈ W := fun q ha => by
                  induction q with
                  | nil => exact ha
                  | cons hadj _ ihq => exact ihq (hW_closed _ ha _ hadj)
                exact hwalk p (by simp [W])
              -- All 7 vertices are distinct, and `{x, y₁, l₂.1}` is an IDS of size 3!
              have hu_x : u ≠ x := (mem_nb.mp hxu_mem).ne
              have hu_y1 : u ≠ y₁ := hy₁u.ne
              have hu_y2 : u ≠ y₂ := hy₂u.ne
              have hu_l1 : u ≠ l₁.1 := l₁.2.1.symm
              have hu_l2 : u ≠ l₂.1 := l₂.2.1.symm
              have hu_z : u ≠ z.1 := z.2.1.symm
              have hx_y1 : x ≠ y₁ := (Finset.mem_erase.mp (hy_eq ▸ Finset.mem_insert_self _ _)).1.symm
              have hx_y2 : x ≠ y₂ := (Finset.mem_erase.mp (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1.symm
              have hx_l1 : x ≠ l₁.1 := fun h => by
                have := hl₁_y1
                rw [← h] at this
                have hm := mem_nb.mpr this
                rw [hx_nbrs, Finset.mem_singleton] at hm
                exact hu_y1 hm.symm
              have hx_l2 : x ≠ l₂.1 := fun h => by
                have := hl₂_y2
                rw [← h] at this
                have hm := mem_nb.mpr this
                rw [hx_nbrs, Finset.mem_singleton] at hm
                exact hu_y2 hm.symm
              have hx_z : x ≠ z.1 := fun h => by
                have := (mem_nb.mp hxu_mem)
                rw [h] at this
                exact z.2.2 this
              have hy1_l1 : y₁ ≠ l₁.1 := hl₁_y1.ne'
              have hy1_z : y₁ ≠ z.1 := hz_y1.ne'
              have hy2_l1 : y₂ ≠ l₁.1 := fun h => by
                rw [← h] at hl₁_d1
                have := hy₂_ge2
                omega
              have hy2_l2 : y₂ ≠ l₂.1 := hl₂_y2.ne'
              have hy2_z : y₂ ≠ z.1 := hz_y2.ne'
              have hl1_l2 : l₁.1 ≠ l₂.1 := fun h => by
                have := (Finset.mem_filter.mp hl₁_mem).2.2
                rw [h] at this
                exact this hl₂_y2
              have hl1_z : l₁.1 ≠ z.1 := fun h => by
                have := (Finset.mem_filter.mp hl₁_mem).2.2
                rw [h] at this
                exact this hz_y2
              have hl2_z : l₂.1 ≠ z.1 := fun h => by
                have := (Finset.mem_filter.mp hl₂_mem).2.1
                rw [h] at this
                exact this hz_y1
              -- Fix `hy1_l2` cleanly via `G.degree y₁ ≥ 2` vs `G.degree l₂.1 = 1`:
              have hy1_l2' : y₁ ≠ l₂.1 := fun h => by rw [h] at hy₁_ge2; omega
              have hW_card : 7 ≤ Fintype.card V := by
                rw [← Finset.card_univ, ← hW_univ]
                simp [W, hu_x, hu_y1, hu_y2, hu_l1, hu_l2, hu_z,
                  hx_y1, hx_y2, hx_l1, hx_l2, hx_z, hy12, hy1_l1, hy1_l2', hy1_z,
                  hy2_l1, hy2_l2, hy2_z, hl1_l2, hl1_z, hl2_z]
              let D3 : Finset V := {x, y₁, l₂.1}
              have hD3_ind : G.IsIndepSet (D3 : Set V) := by
                rw [G.isIndepSet_iff]
                intro a ha b hb hab hadj
                simp only [D3, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                  Set.mem_singleton_iff] at ha hb
                have hxy1_nadj : ¬ G.Adj x y₁ := fun h => by
                  have hm := mem_nb.mpr h
                  rw [hx_nbrs, Finset.mem_singleton] at hm
                  exact hu_y1 hm.symm
                have hxl2_nadj : ¬ G.Adj x l₂.1 := fun h => by
                  have hm := mem_nb.mpr h
                  rw [hx_nbrs, Finset.mem_singleton] at hm
                  exact hu_l2 hm.symm
                have hy1l2_nadj : ¬ G.Adj y₁ l₂.1 := fun h => by
                  have hm := mem_nb.mpr h.symm
                  rw [hl2_nbrs, Finset.mem_singleton] at hm
                  exact hy12 hm
                rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
                · exact (hab rfl).elim
                · exact hxy1_nadj hadj
                · exact hxl2_nadj hadj
                · exact hxy1_nadj hadj.symm
                · exact (hab rfl).elim
                · exact hy1l2_nadj hadj
                · exact hxl2_nadj hadj.symm
                · exact hy1l2_nadj hadj.symm
                · exact (hab rfl).elim
              have hD3_dom : G.IsDominating (D3 : Set V) := fun w => by
                have hwW : w ∈ W := hW_univ ▸ Finset.mem_univ w
                simp only [W, Finset.mem_insert, Finset.mem_singleton] at hwW
                rcases hwW with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact Or.inr ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
                    mem_nb.mp hxu_mem⟩
                · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
                · exact Or.inl (Finset.mem_coe.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
                · exact Or.inr ⟨l₂.1, Finset.mem_coe.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))),
                    hl₂_y2.symm⟩
                · exact Or.inr ⟨y₁, Finset.mem_coe.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hl₁_y1⟩
                · exact Or.inl (Finset.mem_coe.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
                · exact Or.inr ⟨y₁, Finset.mem_coe.mpr
                    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), hz_y1⟩
              have hle := indepDominationNumber_le_of_isIndepDominating G hD3_ind hD3_dom
              have hD3_card : D3.card ≤ 3 :=
                (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
              omega
        · -- Every vertex has degree `1` (`K_2`)
          obtain ⟨x₀, hx₀⟩ := hHasLeaf
          obtain ⟨y₀, hy₀⟩ : ∃ y₀ : V, G.Adj x₀ y₀ := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx₀
            obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x₀).card)
            exact ⟨y₀, mem_nb.mp hy₀⟩
          have hy₀_deg : G.degree y₀ = 1 := by
            have := hpos y₀
            have : ¬ 2 ≤ G.degree y₀ := fun h => hHasGe2 ⟨y₀, h⟩
            omega
          have hW : ∀ w : V, w = x₀ ∨ w = y₀ := fun w => by
            obtain ⟨p⟩ := hConn.preconnected x₀ w
            have hstay : ∀ {a b : V} (q : G.Walk a b),
                (a = x₀ ∨ a = y₀) → (b = x₀ ∨ b = y₀) := fun q => by
              induction q with
              | nil => exact fun h => h
              | @cons a b c hab q ihq =>
                intro ha
                apply ihq
                rcases ha with hax | hay
                · right
                  rw [hax] at hab
                  have hnb1 : b ∈ G.neighborFinset x₀ := mem_nb.mpr hab
                  have hnb2 : y₀ ∈ G.neighborFinset x₀ := mem_nb.mpr hy₀
                  have hc1 : (G.neighborFinset x₀).card = 1 := by
                    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hx₀
                  obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hc1
                  rw [hz0] at hnb1 hnb2
                  simp only [Finset.mem_singleton] at hnb1 hnb2
                  exact hnb1.trans hnb2.symm
                · left
                  rw [hay] at hab
                  have hnb1 : b ∈ G.neighborFinset y₀ := mem_nb.mpr hab
                  have hnb2 : x₀ ∈ G.neighborFinset y₀ := mem_nb.mpr hy₀.symm
                  have hc1 : (G.neighborFinset y₀).card = 1 := by
                    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hy₀_deg
                  obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hc1
                  rw [hz0] at hnb1 hnb2
                  simp only [Finset.mem_singleton] at hnb1 hnb2
                  exact hnb1.trans hnb2.symm
            exact hstay p (Or.inl rfl)
          have hcard2 : Fintype.card V = 2 := by
            have huniv : Finset.univ = ({x₀, y₀} : Finset V) := by
              ext w; simp [hW w]
            rw [← Finset.card_univ, huniv, Finset.card_pair hy₀.ne]
          have hD1 : G.indepDominationNumber ≤ 1 :=
            indepDominationNumber_le_of_isIndepDominating G (D := {x₀})
              (by simp [SimpleGraph.IsIndepSet])
              (fun w => by
                rcases hW w with rfl | rfl
                · exact Or.inl (by simp)
                · exact Or.inr ⟨x₀, by simp, hy₀.symm⟩)
          omega
      · -- No leaf: every vertex has degree ≥ 2; delete all edges at `w` except `s(w, u)`
        push Not at hHasLeaf
        have hall_ge2 : ∀ v : V, 2 ≤ G.degree v := fun v => by
          have := hpos v
          have := hHasLeaf v
          omega
        obtain ⟨w⟩ := hNe
        obtain ⟨u, hu⟩ : ∃ u : V, G.Adj w u := by
          have hw2 := hall_ge2 w
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hw2
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset w).card)
          exact ⟨u, mem_nb.mp hu⟩
        let sdel : Set (Sym2 V) := {e : Sym2 V | ∃ x : V, x ≠ u ∧ G.Adj w x ∧ e = s(w, x)}
        let G' := G.deleteEdges sdel
        have hG'_le : G' ≤ G := SimpleGraph.deleteEdges_le _
        have hdeg_le' : ∀ v : V, G'.degree v ≤ 3 := fun v =>
          (G'.degree_le_of_le hG'_le).trans (hdeg3 v)
        have hG'_adj : ∀ a b : V, G'.Adj a b ↔
            G.Adj a b ∧ ¬ (∃ x : V, x ≠ u ∧ G.Adj w x ∧ s(a, b) = s(w, x)) := by
          intro a b; simp [G', sdel, SimpleGraph.deleteEdges_adj]
        have hpos' : ∀ v : V, 0 < G'.degree v := fun v => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_pos.mpr ?_
          by_cases hvw : v = w
          · subst hvw
            refine ⟨u, mem_nb.mpr ((hG'_adj v u).mpr ⟨hu, ?_⟩)⟩
            rintro ⟨x, hxu, _, heq⟩
            rcases Sym2.eq_iff.mp heq with ⟨_, hu1⟩ | ⟨_, hu1⟩
            · exact hxu hu1.symm
            · exact hu.ne hu1.symm
          · have hdegv := hall_ge2 v
            rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdegv
            obtain ⟨b, hbv, hbu⟩ : ∃ b ∈ G.neighborFinset v, b ≠ w := by
              have hc : 1 ≤ ((G.neighborFinset v).erase w).card := by
                have := Finset.card_erase_le (s := G.neighborFinset v) (a := w)
                by_cases hmw : w ∈ G.neighborFinset v
                · rw [Finset.card_erase_of_mem hmw]; omega
                · rw [Finset.erase_eq_of_notMem hmw]; omega
              obtain ⟨b, hb⟩ := Finset.card_pos.mp hc
              exact ⟨b, Finset.erase_subset _ _ hb, (Finset.mem_erase.mp hb).1⟩
            refine ⟨b, mem_nb.mpr ((hG'_adj v b).mpr ⟨mem_nb.mp hbv, ?_⟩)⟩
            rintro ⟨x, _, _, heq⟩
            rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨-, rfl⟩
            · exact hvw rfl
            · exact hbu rfl
        have hedge_lt : G'.edgeFinset.card < G.edgeFinset.card := by
          have hw2 := hall_ge2 w
          rw [← SimpleGraph.card_neighborFinset_eq_degree] at hw2
          obtain ⟨x, hx, hxu⟩ : ∃ x ∈ G.neighborFinset w, x ≠ u := by
            have hu_mem : u ∈ G.neighborFinset w := mem_nb.mpr hu
            have hc : 0 < ((G.neighborFinset w).erase u).card := by
              rw [Finset.card_erase_of_mem hu_mem]; omega
            obtain ⟨x, hx⟩ := Finset.card_pos.mp hc
            exact ⟨x, Finset.erase_subset _ _ hx, (Finset.mem_erase.mp hx).1⟩
          have hwx : G.Adj w x := mem_nb.mp hx
          have he_in : s(w, x) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hwx
          have he_out : s(w, x) ∉ G'.edgeFinset := by
            intro hin
            have hadj := (hG'_adj w x).mp (SimpleGraph.mem_edgeFinset.mp hin)
            exact hadj.2 ⟨x, hxu, hwx, rfl⟩
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun e he => SimpleGraph.mem_edgeFinset.mpr
                (SimpleGraph.edgeSet_mono hG'_le (SimpleGraph.mem_edgeFinset.mp he)),
              fun h => he_out (h ▸ he_in)⟩)
        have hIH := ih (Fintype.card V + G'.edgeFinset.card) (by omega) G' (le_refl _) hdeg_le' hpos'
        have hlem := indepDominationNumber_le_deleteEdges_except G w u hu
        change G.indepDominationNumber ≤ G'.indepDominationNumber at hlem
        omega
    · -- Not connected (with `Nonempty V`): split off one connected component `c`
      obtain ⟨v₀⟩ := hNe
      let c := G.connectedComponentMk v₀
      let s : Finset V := Finset.univ.filter fun v => G.connectedComponentMk v = c
      let t : Finset V := Finset.univ.filter fun v => G.connectedComponentMk v ≠ c
      have hs_ne : s.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have ht_ne : t.Nonempty := by
        by_contra ht0
        rw [Finset.not_nonempty_iff_eq_empty] at ht0
        have hall : ∀ v : V, G.connectedComponentMk v = c := fun v => by
          by_contra hnv
          have : v ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnv⟩
          rw [ht0] at this; simp at this
        exact hConn
          { preconnected := fun u v => ConnectedComponent.exact ((hall u).trans (hall v).symm)
            nonempty := ⟨v₀⟩ }
      have hdisj : Disjoint s t := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (Finset.mem_filter.mp hv2).2 (Finset.mem_filter.mp hv1).2
      have huniv : s ∪ t = Finset.univ := by
        ext v
        simp only [s, t, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => eq_or_ne _ _⟩
      have hnoedge : ∀ a ∈ s, ∀ b ∈ t, ¬ G.Adj a b := fun a ha b hb hadj => by
        have hca := (Finset.mem_filter.mp ha).2
        have hcb := (Finset.mem_filter.mp hb).2
        exact hcb ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hca)
      have hs_closed : ∀ a ∈ s, ∀ b : V, G.Adj a b → b ∈ s := fun a ha b hab =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm.trans (Finset.mem_filter.mp ha).2⟩
      have ht_closed : ∀ a ∈ t, ∀ b : V, G.Adj a b → b ∈ t := fun a ha b hab =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hcb =>
          (Finset.mem_filter.mp ha).2
            ((ConnectedComponent.connectedComponentMk_eq_of_adj hab).trans hcb)⟩
      let Gs := G.induce (s : Set V)
      let Gt := G.induce (t : Set V)
      have hcs : Fintype.card (s : Set V) = s.card := Fintype.card_coe s
      have hct : Fintype.card (t : Set V) = t.card := Fintype.card_coe t
      have hcard_sum : Fintype.card (s : Set V) + Fintype.card (t : Set V) = Fintype.card V := by
        rw [hcs, hct, ← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ]
      have hcs_lt : Fintype.card (s : Set V) < Fintype.card V := by
        have htp : 0 < Fintype.card (t : Set V) := by
          rw [hct]; exact Finset.card_pos.mpr ht_ne
        omega
      have hct_lt : Fintype.card (t : Set V) < Fintype.card V := by
        have hsp : 0 < Fintype.card (s : Set V) := by
          rw [hcs]; exact Finset.card_pos.mpr hs_ne
        omega
      have hes_le : Gs.edgeFinset.card ≤ G.edgeFinset.card :=
        Finset.card_le_card_of_injOn (Sym2.map Subtype.val)
          (fun e he => by
            rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (show G.Adj a.1 b.1 from he))
          (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
      have het_le : Gt.edgeFinset.card ≤ G.edgeFinset.card :=
        Finset.card_le_card_of_injOn (Sym2.map Subtype.val)
          (fun e he => by
            rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at he
            induction e using Sym2.ind with
            | _ a b => exact SimpleGraph.mem_edgeFinset.mpr (show G.Adj a.1 b.1 from he))
          (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h)
      have hdegs : ∀ u : (s : Set V), Gs.degree u = G.degree u.1 :=
        degree_induce_of_isolated_closed G s hs_closed
      have hdegt : ∀ u : (t : Set V), Gt.degree u = G.degree u.1 :=
        degree_induce_of_isolated_closed G t ht_closed
      have hIHs := ih (Fintype.card (s : Set V) + Gs.edgeFinset.card) (by omega) Gs
        (le_refl _) (fun u => by rw [hdegs]; exact hdeg3 u.1) (fun u => by rw [hdegs]; exact hpos u.1)
      have hIHt := ih (Fintype.card (t : Set V) + Gt.edgeFinset.card) (by omega) Gt
        (le_refl _) (fun u => by rw [hdegt]; exact hdeg3 u.1) (fun u => by rw [hdegt]; exact hpos u.1)
      have hsplit := indepDominationNumber_eq_add_of_partition G s t hdisj huniv hnoedge
      change G.indepDominationNumber = Gs.indepDominationNumber + Gt.indepDominationNumber at hsplit
      omega

/-- Every isolate-free finite simple graph with maximum degree `≤ 3` satisfies
`2 * i(G) ≤ |V|`. -/
theorem subcubic_indepDominationNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : G.maxDegree ≤ 3) (hpos : ∀ v : V, 0 < G.degree v) :
    2 * G.indepDominationNumber ≤ Fintype.card V :=
  subcubic_indepDominationNumber_aux (Fintype.card V + G.edgeFinset.card) G (le_refl _)
    (fun v => (G.degree_le_maxDegree v).trans hdeg3) hpos

end SubcubicBound

end IndepDomination
