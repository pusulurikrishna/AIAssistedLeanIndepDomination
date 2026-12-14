module

/-
Copyright (c) 2026 Krishna Pusuluri and AI Assistants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import IndepDomination.SelectionLemmas

@[expose] public section

/-!
# Special-Component Counting and `G - N[v]` Reduction

Formalizes:
- Graph isomorphism invariance `isDeltaSpecial_congr`,
- `compVerts` and `numSpecialComp` (`n_Δ(G)`),
- `isoCount_le_numSpecialComp` and `exists_nontrivial_special_comp_of_iso_lt`,
- Connected and disjoint-partition identities for `numSpecialComp`, and
- `numSpecialComp_complClosedNbr_eq_isoCount`: whenever every vertex of degree `≥ 2` in
  `G` has at least one degree-`1` neighbor, `G - N[v]` has zero non-trivial `Δ`-special
  components for every `v : V`.
-/

open SimpleGraph Finset

namespace IndepDomination

section IsoInvariance

/-- `InCycle` is preserved by graph isomorphisms. -/
lemma inCycle_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : InCycle G v ↔ InCycle H (e v) := by
  constructor
  · rintro ⟨w, hvw, ⟨p⟩⟩
    refine ⟨e w, e.map_adj_iff.mpr hvw, ?_⟩
    let G' := G.deleteEdges ({s(v, w)} : Set (Sym2 V))
    let H' := H.deleteEdges ({s(e v, e w)} : Set (Sym2 W))
    have lift : ∀ {a b : V}, G'.Walk a b → H'.Walk (e a) (e b) := fun q => by
      induction q with
      | nil => exact .nil
      | @cons x y _ hxy _ ih =>
        rw [SimpleGraph.deleteEdges_adj] at hxy
        have hstep : H'.Adj (e x) (e y) := by
          rw [SimpleGraph.deleteEdges_adj, e.map_adj_iff]
          refine ⟨hxy.1, fun heq => hxy.2 ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inl ⟨e.injective hx, e.injective hy⟩
          · exact Or.inr ⟨e.injective hx, e.injective hy⟩
        exact .cons hstep ih
    exact ⟨lift p⟩
  · rintro ⟨w, hvw, ⟨p⟩⟩
    have hw' : G.Adj v (e.symm w) := by simpa using e.symm.map_adj_iff.mpr hvw
    refine ⟨e.symm w, hw', ?_⟩
    let H' := H.deleteEdges ({s(e v, w)} : Set (Sym2 W))
    let G' := G.deleteEdges ({s(v, e.symm w)} : Set (Sym2 V))
    have lift : ∀ {a b : W}, H'.Walk a b → G'.Walk (e.symm a) (e.symm b) := fun q => by
      induction q with
      | nil => exact .nil
      | @cons x y _ hxy _ ih =>
        rw [SimpleGraph.deleteEdges_adj] at hxy
        have hstep : G'.Adj (e.symm x) (e.symm y) := by
          rw [SimpleGraph.deleteEdges_adj, e.symm.map_adj_iff]
          refine ⟨hxy.1, fun heq => hxy.2 ?_⟩
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inl ⟨by simpa using congrArg e hx, by simpa using congrArg e hy⟩
          · exact Or.inr ⟨by simpa using congrArg e hx, by simpa using congrArg e hy⟩
        exact .cons hstep ih
    exact ⟨(lift p).copy (e.symm_apply_apply v) rfl⟩

private lemma isDeltaSpecial_congr_fwd {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {Δ : ℕ} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (iso : G₁ ≃g G₂)
    (hSp : IsDeltaSpecial Δ G₁) : IsDeltaSpecial Δ G₂ := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hreach : ∀ a b : V₂, G₂.Reachable a b := fun a b => by
      obtain ⟨q⟩ := hSp.1.preconnected (iso.symm a) (iso.symm b)
      exact ⟨(q.map iso.toHom).copy (iso.apply_symm_apply a) (iso.apply_symm_apply b)⟩
    obtain ⟨v₀⟩ := hSp.1.nonempty
    exact { preconnected := hreach, nonempty := ⟨iso v₀⟩ }
  · intro v hv
    have hv1 : InCycle G₁ (iso.symm v) := (inCycle_congr iso.symm v).mp hv
    have hd1 := hSp.2.1 (iso.symm v) hv1
    rw [← hd1, ← SimpleGraph.card_neighborFinset_eq_degree,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun w _ => iso.symm w)
      (fun w hw => by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact iso.symm.map_adj_iff.mpr hw)
      (fun _ _ _ _ h => iso.symm.injective h)
      (fun w hw => by
        rw [SimpleGraph.mem_neighborFinset] at hw
        exact ⟨iso w, (SimpleGraph.mem_neighborFinset G₂ v (iso w)).mpr
          (by simpa using iso.map_adj_iff.mpr hw), iso.symm_apply_apply w⟩)
  · intro a b hab
    rcases hSp.2.2.1 (iso.symm a) (iso.symm b) (iso.symm.map_adj_iff.mpr hab) with ha | hb
    · exact Or.inl (by simpa using (inCycle_congr iso (iso.symm a)).mp ha)
    · exact Or.inr (by simpa using (inCycle_congr iso (iso.symm b)).mp hb)
  · intro c₂
    let X₁ := {v : V₁ | InCycle G₁ v}
    let X₂ := {v : V₂ | InCycle G₂ v}
    let GX₁ := G₁.induce X₁
    let GX₂ := G₂.induce X₂
    obtain ⟨x₀, hx0⟩ := c₂.exists_rep
    have hx0_1 : InCycle G₁ (iso.symm x₀.1) := (inCycle_congr iso.symm x₀.1).mp x₀.2
    let c₁ := GX₁.connectedComponentMk ⟨iso.symm x₀.1, hx0_1⟩
    set C₂ := Finset.univ.filter fun v : V₂ =>
      ∃ hv : InCycle G₂ v, GX₂.connectedComponentMk ⟨v, hv⟩ = c₂
    set C₁ := Finset.univ.filter fun v : V₁ =>
      ∃ hv : InCycle G₁ v, GX₁.connectedComponentMk ⟨v, hv⟩ = c₁
    let hmap_iso : GX₁ ≃g GX₂ :=
      { toFun := fun z => ⟨iso z.1, (inCycle_congr iso z.1).mp z.2⟩
        invFun := fun z => ⟨iso.symm z.1, (inCycle_congr iso.symm z.1).mp z.2⟩
        left_inv := fun z => Subtype.ext (iso.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (iso.apply_symm_apply z.1)
        map_rel_iff' := fun {a b} => iso.map_rel_iff }
    have hmap_val : ∀ z : X₁, (hmap_iso z).1 = iso z.1 := fun _ => rfl
    have hmap_symm_val : ∀ z : X₂, (hmap_iso.symm z).1 = iso.symm z.1 := fun _ => rfl
    have himg : C₁.image iso = C₂ := by
      ext v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨hw1, hwc⟩ := (Finset.mem_filter.mp hw).2
        have hv2 := (inCycle_congr iso w).mp hw1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv2, ?_⟩
        rw [← hx0]
        apply ConnectedComponent.eq.mpr
        obtain ⟨q⟩ := ConnectedComponent.exact hwc
        exact ⟨(q.map hmap_iso.toHom).copy (Subtype.ext (hmap_val ⟨w, hw1⟩))
          (Subtype.ext ((hmap_val ⟨iso.symm x₀.1, hx0_1⟩).trans (iso.apply_symm_apply x₀.1)))⟩
      · intro hv
        obtain ⟨hv2, hvc⟩ := (Finset.mem_filter.mp hv).2
        have hw1 := (inCycle_congr iso.symm v).mp hv2
        refine ⟨iso.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1, ?_⟩, iso.apply_symm_apply v⟩
        apply ConnectedComponent.eq.mpr
        obtain ⟨q⟩ := ConnectedComponent.exact (hvc.trans hx0.symm)
        exact ⟨(q.map hmap_iso.symm.toHom).copy (Subtype.ext (hmap_symm_val ⟨v, hv2⟩))
          (Subtype.ext (hmap_symm_val x₀))⟩
    have hcard_eq : C₁.card = C₂.card := by
      rw [← himg, Finset.card_image_of_injective _ iso.injective]
    rcases hSp.2.2.2 c₁ with ⟨hc1, hcliq⟩ | ⟨hc1, hcliq⟩ | ⟨h4, hodd, h3, hreg⟩
    · left
      refine ⟨hcard_eq.symm.trans hc1, fun a ha b hb hab => ?_⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp (himg.symm ▸ ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hb)
      exact iso.map_adj_iff.mpr (hcliq a' ha' b' hb' (fun h => hab (congrArg iso h)))
    · right; left
      refine ⟨hcard_eq.symm.trans hc1, fun a ha b hb hab => ?_⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp (himg.symm ▸ ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp (himg.symm ▸ hb)
      exact iso.map_adj_iff.mpr (hcliq a' ha' b' hb' (fun h => hab (congrArg iso h)))
    · right; right
      refine ⟨h4, hcard_eq ▸ hodd, hcard_eq ▸ h3, fun a ha => ?_⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp (himg.symm ▸ ha)
      rw [← hreg a' ha']
      refine Finset.card_bij (fun w _ => iso.symm w)
        (fun w hw => by
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw ⊢
          exact ⟨by simpa [iso.symm_apply_apply] using iso.symm.map_adj_iff.mpr hw.1,
            (inCycle_congr iso.symm w).mp hw.2⟩)
        (fun _ _ _ _ h => iso.symm.injective h)
        (fun w hw => by
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hw
          exact ⟨iso w, Finset.mem_filter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G₂ (iso a') (iso w)).mpr (iso.map_adj_iff.mpr hw.1),
              (inCycle_congr iso w).mp hw.2⟩, iso.symm_apply_apply w⟩)

/-- `IsDeltaSpecial` is invariant under graph isomorphism. -/
theorem isDeltaSpecial_congr {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {Δ : ℕ} {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsDeltaSpecial Δ G ↔ IsDeltaSpecial Δ H :=
  ⟨isDeltaSpecial_congr_fwd e, isDeltaSpecial_congr_fwd e.symm⟩

/-- Induced graph on `Finset.univ` is isomorphic to the original graph. -/
def induceUnivEquiv {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G where
  toFun x := x.1
  invFun x := ⟨x, Finset.mem_univ x⟩
  left_inv x := Subtype.eta x _
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end IsoInvariance

section ComponentCounting

/-- Vertices in connected component `c` of `G`. -/
noncomputable def compVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.ConnectedComponent) : Finset V :=
  letI := Classical.propDecidable
  Finset.univ.filter fun v : V => G.connectedComponentMk v = c

lemma mem_compVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c : G.ConnectedComponent} {v : V} :
    v ∈ compVerts G c ↔ G.connectedComponentMk v = c := by
  classical
  simp [compVerts]

/-- Every component graph `G.induce (compVerts G c)` is connected. -/
lemma connected_induce_compVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) (c : G.ConnectedComponent) :
    (G.induce (compVerts G c : Set V)).Connected := by
  classical
  obtain ⟨v₀, hv0⟩ := c.exists_rep
  have hv0_mem : v₀ ∈ compVerts G c := mem_compVerts.mpr hv0
  have hclosed : ∀ a ∈ (compVerts G c : Set V), ∀ b : V, G.Adj a b → b ∈ (compVerts G c : Set V) := by
    intro a ha b hab
    rw [Finset.mem_coe, mem_compVerts] at ha ⊢
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm.trans ha
  have hreach : ∀ a b : (compVerts G c : Set V), (G.induce (compVerts G c : Set V)).Reachable a b := by
    intro a b
    have hca : G.connectedComponentMk a.1 = c := mem_compVerts.mp a.2
    have hcb : G.connectedComponentMk b.1 = c := mem_compVerts.mp b.2
    obtain ⟨p⟩ := ConnectedComponent.exact (hca.trans hcb.symm)
    have lift : ∀ {s t : V} (q : G.Walk s t) (hs : s ∈ compVerts G c) (ht : t ∈ compVerts G c),
        (G.induce (compVerts G c : Set V)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ := by
      intro s t q
      induction q with
      | nil => intro hs ht; exact Reachable.refl _
      | @cons x y _ hxy _ ih =>
        intro hx ht
        have hy : y ∈ compVerts G c := hclosed x hx y hxy
        exact (show (G.induce (compVerts G c : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy).reachable.trans
          (ih hy ht)
    exact lift p a.2 b.2
  exact { preconnected := hreach, nonempty := ⟨⟨v₀, hv0_mem⟩⟩ }

/-- Finite set of all connected components of `G` via image of `Finset.univ`. -/
noncomputable def allComponents {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset G.ConnectedComponent :=
  letI := Classical.propDecidable
  Finset.univ.image G.connectedComponentMk

lemma mem_allComponents {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) : c ∈ allComponents G := by
  classical
  obtain ⟨v, rfl⟩ := c.exists_rep
  exact Finset.mem_image_of_mem _ (Finset.mem_univ v)

/-- Number of connected components of `G` whose induced subgraph is `Δ`-special (`n_Δ(G)`). -/
noncomputable def numSpecialComp {V : Type*} [Fintype V] [DecidableEq V]
    (Δ : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  letI := Classical.propDecidable
  ((allComponents G).filter fun c : G.ConnectedComponent =>
    IsDeltaSpecial Δ (G.induce (compVerts G c : Set V))).card

lemma numSpecialComp_eq_filter_card {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidablePred fun c : G.ConnectedComponent =>
      IsDeltaSpecial Δ (G.induce (compVerts G c : Set V))] :
    numSpecialComp Δ G = ((allComponents G).filter fun c : G.ConnectedComponent =>
      IsDeltaSpecial Δ (G.induce (compVerts G c : Set V))).card := by
  unfold numSpecialComp
  convert rfl

/-- Every isolated vertex (`G.degree v = 0`) generates a singleton `Δ`-special component. -/
lemma isoCount_le_numSpecialComp {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] :
    isoCount G ≤ numSpecialComp Δ G := by
  classical
  let iso : Finset V := Finset.univ.filter fun v : V => G.degree v = 0
  let specC := (allComponents G).filter fun c : G.ConnectedComponent =>
    IsDeltaSpecial Δ (G.induce (compVerts G c : Set V))
  rw [isoCount, numSpecialComp_eq_filter_card G]
  refine Finset.card_le_card_of_injOn (fun v => G.connectedComponentMk v) ?_ ?_
  · intro v hv
    have hv0 : G.degree v = 0 := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨mem_allComponents G _, ?_⟩
    have hconn := connected_induce_compVerts G (G.connectedComponentMk v)
    have hall : ∀ x : (compVerts G (G.connectedComponentMk v) : Set V), x.1 = v := fun x => by
      obtain ⟨p⟩ := ConnectedComponent.exact (mem_compVerts.mp x.2).symm
      have walk_eq : ∀ {a b : V} (q : G.Walk a b), G.degree a = 0 → a = b := by
        intro a b q hd
        cases q with
        | nil => rfl
        | @cons _ w _ haw _ =>
          exfalso
          have hpos : 0 < (G.neighborFinset a).card :=
            Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset G a w).mpr haw⟩
          rw [SimpleGraph.card_neighborFinset_eq_degree, hd] at hpos
          omega
      exact (walk_eq p hv0).symm
    have hnC : ∀ x : (compVerts G (G.connectedComponentMk v) : Set V),
        ¬ InCycle (G.induce (compVerts G (G.connectedComponentMk v) : Set V)) x := by
      rintro ⟨x, hx⟩ ⟨⟨w, hw⟩, hxw, _⟩
      exact G.ne_of_adj hxw ((hall ⟨x, hx⟩).trans (hall ⟨w, hw⟩).symm)
    refine ⟨hconn, ?_, ?_, ?_⟩
    · intro x hx; exact (hnC x hx).elim
    · intro a b hab; exact ((G.induce _).ne_of_adj hab (Subtype.ext ((hall a).trans (hall b).symm))).elim
    · intro c0
      obtain ⟨x0, _⟩ := c0.exists_rep
      exact (hnC x0.1 x0.2).elim
  · intro u hu v hv heq
    have hu0 : G.degree u = 0 := (Finset.mem_filter.mp hu).2
    obtain ⟨p⟩ := ConnectedComponent.exact heq
    cases p with
    | nil => rfl
    | @cons _ b _ hub _ =>
      exfalso
      have hpos : 0 < (G.neighborFinset u).card :=
        Finset.card_pos.mpr ⟨b, (SimpleGraph.mem_neighborFinset G u b).mpr hub⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree, hu0] at hpos
      omega

/-- If `isoCount G < numSpecialComp Δ G`, then `G` has a connected component of size `≥ 2`
whose induced graph is `Δ`-special. -/
lemma exists_nontrivial_special_comp_of_iso_lt {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlt : isoCount G < numSpecialComp Δ G) :
    ∃ c : G.ConnectedComponent, 2 ≤ (compVerts G c).card ∧
      IsDeltaSpecial Δ (G.induce (compVerts G c : Set V)) := by
  classical
  set specC := (allComponents G).filter fun c : G.ConnectedComponent =>
    IsDeltaSpecial Δ (G.induce (compVerts G c : Set V))
  rw [numSpecialComp_eq_filter_card G] at hlt
  change isoCount G < specC.card at hlt
  by_contra hnone
  push Not at hnone
  have hle : ∀ c ∈ specC, (compVerts G c).card = 1 := fun c hc => by
    have hsp := (Finset.mem_filter.mp hc).2
    have hlt2 : ¬ 2 ≤ (compVerts G c).card := fun h2 => hnone c h2 hsp
    have hpos : 1 ≤ (compVerts G c).card := by
      obtain ⟨v, hv⟩ := c.exists_rep
      exact Finset.card_pos.mpr ⟨v, mem_compVerts.mpr hv⟩
    omega
  have hsub : ∀ c ∈ specC, ∃ v, compVerts G c = {v} ∧ G.degree v = 0 := fun c hc => by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (hle c hc)
    refine ⟨v, hv, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hc_v : G.connectedComponentMk v = c := mem_compVerts.mp (hv ▸ Finset.mem_singleton_self v)
    have hw_mem : w ∈ compVerts G c :=
      mem_compVerts.mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm.trans hc_v)
    rw [hv, Finset.mem_singleton] at hw_mem
    exact G.ne_of_adj hw hw_mem.symm
  have hle_iso : specC.card ≤ isoCount G := by
    let iso : Finset V := Finset.univ.filter fun v : V => G.degree v = 0
    let f : G.ConnectedComponent → V := fun c => c.exists_rep.choose
    have hf_in_comp : ∀ c : G.ConnectedComponent, f c ∈ compVerts G c := fun c =>
      mem_compVerts.mpr c.exists_rep.choose_spec
    have hf_iso : ∀ c ∈ specC, f c ∈ iso := fun c hc => by
      obtain ⟨v, hv, hv0⟩ := hsub c hc
      have hf_mem : f c ∈ compVerts G c := hf_in_comp c
      rw [hv, Finset.mem_singleton] at hf_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mem ▸ hv0⟩
    have hf_inj : Set.InjOn f specC := fun c1 hc1 c2 hc2 heq => by
      have hc1_eq : G.connectedComponentMk (f c1) = c1 := mem_compVerts.mp (hf_in_comp c1)
      have hc2_eq : G.connectedComponentMk (f c2) = c2 := mem_compVerts.mp (hf_in_comp c2)
      rw [← hc1_eq, ← hc2_eq, heq]
    exact Finset.card_le_card_of_injOn f hf_iso hf_inj
  change specC.card ≤ isoCount G at hle_iso
  omega

/-- If `G` is connected and `Δ`-special, then `numSpecialComp Δ G = 1`. -/
lemma numSpecialComp_eq_one_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hSp : IsDeltaSpecial Δ G) :
    numSpecialComp Δ G = 1 := by
  classical
  obtain ⟨v₀⟩ := hConn.nonempty
  let c₀ := G.connectedComponentMk v₀
  have hc_all : ∀ c : G.ConnectedComponent, c = c₀ := fun c => by
    obtain ⟨w, hw⟩ := c.exists_rep
    rw [← hw]
    exact ConnectedComponent.eq.mpr (hConn.preconnected w v₀)
  have hcomp_univ : compVerts G c₀ = Finset.univ := by
    ext v; simp only [mem_compVerts, Finset.mem_univ, iff_true]
    exact ConnectedComponent.eq.mpr (hConn.preconnected v v₀)
  have hiso_spec : IsDeltaSpecial Δ (G.induce (compVerts G c₀ : Set V)) := by
    have e1 : G.induce (compVerts G c₀ : Set V) ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
      { toFun := fun x => ⟨x.1, Finset.mem_univ x.1⟩
        invFun := fun x => ⟨x.1, by rw [hcomp_univ]; exact Finset.mem_univ x.1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := Iff.rfl }
    exact (isDeltaSpecial_congr e1).trans (isDeltaSpecial_congr (induceUnivEquiv G)) |>.mpr hSp
  rw [numSpecialComp_eq_filter_card G]
  have hfilt : ((allComponents G).filter fun c : G.ConnectedComponent =>
      IsDeltaSpecial Δ (G.induce (compVerts G c : Set V))) = {c₀} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro _; exact hc_all c
    · intro h; subst h; exact ⟨mem_allComponents G c₀, hiso_spec⟩
  rw [hfilt, Finset.card_singleton]

/-- If `G` is connected and not `Δ`-special, then `numSpecialComp Δ G = 0`. -/
lemma numSpecialComp_eq_zero_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hNotSp : ¬ IsDeltaSpecial Δ G) :
    numSpecialComp Δ G = 0 := by
  classical
  obtain ⟨v₀⟩ := hConn.nonempty
  let c₀ := G.connectedComponentMk v₀
  have hc_all : ∀ c : G.ConnectedComponent, c = c₀ := fun c => by
    obtain ⟨w, hw⟩ := c.exists_rep
    rw [← hw]
    exact ConnectedComponent.eq.mpr (hConn.preconnected w v₀)
  have hcomp_univ : compVerts G c₀ = Finset.univ := by
    ext v; simp only [mem_compVerts, Finset.mem_univ, iff_true]
    exact ConnectedComponent.eq.mpr (hConn.preconnected v v₀)
  have hnot_c0 : ¬ IsDeltaSpecial Δ (G.induce (compVerts G c₀ : Set V)) := by
    intro hsp
    have e1 : G.induce (compVerts G c₀ : Set V) ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
      { toFun := fun x => ⟨x.1, Finset.mem_univ x.1⟩
        invFun := fun x => ⟨x.1, by rw [hcomp_univ]; exact Finset.mem_univ x.1⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := Iff.rfl }
    exact hNotSp (((isDeltaSpecial_congr e1).trans (isDeltaSpecial_congr (induceUnivEquiv G))).mp hsp)
  rw [numSpecialComp_eq_filter_card G]
  have hfilt : ((allComponents G).filter fun c : G.ConnectedComponent =>
      IsDeltaSpecial Δ (G.induce (compVerts G c : Set V))) = ∅ := by
    ext c
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨_, hc⟩
    rw [hc_all c] at hc
    exact hnot_c0 hc
  rw [hfilt, Finset.card_empty]

/-- Component special-count adds across a disjoint partition with no cross-edges. -/
lemma numSpecialComp_eq_add_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (s t : Finset V)
    (hdisj : Disjoint s t) (huniv : s ∪ t = Finset.univ)
    (hnoedge : ∀ u ∈ s, ∀ v ∈ t, ¬ G.Adj u v) :
    numSpecialComp Δ G =
      numSpecialComp Δ (G.induce (s : Set V)) + numSpecialComp Δ (G.induce (t : Set V)) := by
  classical
  let Gs := G.induce (s : Set V)
  let Gt := G.induce (t : Set V)
  have hmem_s_or_t : ∀ v : V, v ∈ s ∨ v ∈ t := fun v => by
    have : v ∈ s ∪ t := huniv ▸ Finset.mem_univ v
    exact Finset.mem_union.mp this
  have hwalk_s : ∀ {a b : V}, G.Walk a b → a ∈ s → b ∈ s := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons x y _ hxy _ ih =>
      apply ih
      rcases hmem_s_or_t y with hy | hy
      · exact hy
      · exact (hnoedge x ha y hy hxy).elim
  have hwalk_t : ∀ {a b : V}, G.Walk a b → a ∈ t → b ∈ t := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons x y _ hxy _ ih =>
      apply ih
      rcases hmem_s_or_t y with hy | hy
      · exact (hnoedge y hy x ha hxy.symm).elim
      · exact hy
  have lift_s : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ s),
      Gs.Reachable ⟨a, ha⟩ ⟨b, hwalk_s q ha⟩ := by
    intro a b q
    induction q with
    | nil => intro _; exact Reachable.refl _
    | @cons x y _ hxy _ ih =>
      intro hx
      have hy : y ∈ s := by
        rcases hmem_s_or_t y with h | h
        · exact h
        · exact (hnoedge x hx y h hxy).elim
      exact (show Gs.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy).reachable.trans (ih hy)
  have lift_t : ∀ {a b : V} (q : G.Walk a b) (ha : a ∈ t),
      Gt.Reachable ⟨a, ha⟩ ⟨b, hwalk_t q ha⟩ := by
    intro a b q
    induction q with
    | nil => intro _; exact Reachable.refl _
    | @cons x y _ hxy _ ih =>
      intro hx
      have hy : y ∈ t := by
        rcases hmem_s_or_t y with h | h
        · exact (hnoedge y h x hx hxy.symm).elim
        · exact h
      exact (show Gt.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy).reachable.trans (ih hy)
  let toComp : Gs.ConnectedComponent ⊕ Gt.ConnectedComponent → G.ConnectedComponent
    | Sum.inl cs => Quot.liftOn cs (fun v => G.connectedComponentMk v.1) fun _ _ ⟨q⟩ =>
        ConnectedComponent.eq.mpr ⟨q.map { toFun := Subtype.val, map_rel' := fun h => h }⟩
    | Sum.inr ct => Quot.liftOn ct (fun v => G.connectedComponentMk v.1) fun _ _ ⟨q⟩ =>
        ConnectedComponent.eq.mpr ⟨q.map { toFun := Subtype.val, map_rel' := fun h => h }⟩
  let ofComp : G.ConnectedComponent → Gs.ConnectedComponent ⊕ Gt.ConnectedComponent :=
    fun c => Quot.liftOn c
      (fun v => if hv : v ∈ s then Sum.inl (Gs.connectedComponentMk ⟨v, hv⟩)
        else Sum.inr (Gt.connectedComponentMk ⟨v, (hmem_s_or_t v).resolve_left hv⟩))
      fun a b ⟨q⟩ => by
        by_cases ha : a ∈ s
        · have hb := hwalk_s q ha
          rw [dif_pos ha, dif_pos hb]
          congr 1; exact ConnectedComponent.eq.mpr (lift_s q ha)
        · have hat := (hmem_s_or_t a).resolve_left ha
          have hbt := hwalk_t q hat
          have hb : b ∉ s := fun hbs => (Finset.disjoint_left.mp hdisj) hbs hbt
          rw [dif_neg ha, dif_neg hb]
          congr 1; exact ConnectedComponent.eq.mpr (lift_t q hat)
  have h_of_inl : ∀ (v : V) (hv : v ∈ s),
      ofComp (G.connectedComponentMk v) = Sum.inl (Gs.connectedComponentMk ⟨v, hv⟩) := by
    intro v hv
    change (if h : v ∈ s then _ else _) = _
    split_ifs <;> first | rfl | contradiction
  have h_of_inr : ∀ (v : V) (hvt : v ∈ t),
      ofComp (G.connectedComponentMk v) = Sum.inr (Gt.connectedComponentMk ⟨v, hvt⟩) := by
    intro v hvt
    change (if h : v ∈ s then _ else _) = _
    split_ifs with h
    · exact (Finset.disjoint_left.mp hdisj h hvt).elim
    · rfl
  let e : (Gs.ConnectedComponent ⊕ Gt.ConnectedComponent) ≃ G.ConnectedComponent :=
    { toFun := toComp
      invFun := ofComp
      left_inv := fun x => by
        rcases x with cs | ct
        · obtain ⟨⟨v, hvs⟩, rfl⟩ := cs.exists_rep
          exact h_of_inl v hvs
        · obtain ⟨⟨v, hvt⟩, rfl⟩ := ct.exists_rep
          exact h_of_inr v hvt
      right_inv := fun c => by
        obtain ⟨v, rfl⟩ := c.exists_rep
        change toComp (ofComp (G.connectedComponentMk v)) = G.connectedComponentMk v
        by_cases hv : v ∈ s
        · rw [h_of_inl v hv]; rfl
        · have hvt := (hmem_s_or_t v).resolve_left hv
          rw [h_of_inr v hvt]; rfl }
  have hspec_s : ∀ cs : Gs.ConnectedComponent,
      IsDeltaSpecial Δ (G.induce (compVerts G (toComp (Sum.inl cs)) : Set V)) ↔
        IsDeltaSpecial Δ (Gs.induce (compVerts Gs cs : Set (s : Set V))) := fun cs => by
    obtain ⟨⟨v, hvs⟩, rfl⟩ := cs.exists_rep
    let e_ind : Gs.induce (compVerts Gs (Gs.connectedComponentMk ⟨v, hvs⟩) : Set (s : Set V)) ≃g
        G.induce (compVerts G (toComp (Sum.inl (Gs.connectedComponentMk ⟨v, hvs⟩))) : Set V) :=
      { toFun := fun x => ⟨x.1.1, by
          obtain ⟨q⟩ := ConnectedComponent.exact (mem_compVerts.mp x.2)
          exact mem_compVerts.mpr (ConnectedComponent.eq.mpr
            ⟨q.map { toFun := Subtype.val, map_rel' := fun h => h }⟩)⟩
        invFun := fun x => ⟨⟨x.1, by
          obtain ⟨q⟩ := ConnectedComponent.exact (mem_compVerts.mp x.2)
          exact hwalk_s q.reverse hvs⟩, by
          obtain ⟨q⟩ := ConnectedComponent.exact (mem_compVerts.mp x.2)
          exact mem_compVerts.mpr (ConnectedComponent.eq.mpr (lift_s q _))⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := Iff.rfl }
    exact (isDeltaSpecial_congr e_ind).symm
  have hspec_t : ∀ ct : Gt.ConnectedComponent,
      IsDeltaSpecial Δ (G.induce (compVerts G (toComp (Sum.inr ct)) : Set V)) ↔
        IsDeltaSpecial Δ (Gt.induce (compVerts Gt ct : Set (t : Set V))) := fun ct => by
    obtain ⟨⟨v, hvt⟩, rfl⟩ := ct.exists_rep
    let e_ind : Gt.induce (compVerts Gt (Gt.connectedComponentMk ⟨v, hvt⟩) : Set (t : Set V)) ≃g
        G.induce (compVerts G (toComp (Sum.inr (Gt.connectedComponentMk ⟨v, hvt⟩))) : Set V) :=
      { toFun := fun x => ⟨x.1.1, by
          obtain ⟨q⟩ := ConnectedComponent.exact (mem_compVerts.mp x.2)
          exact mem_compVerts.mpr (ConnectedComponent.eq.mpr
            ⟨q.map { toFun := Subtype.val, map_rel' := fun h => h }⟩)⟩
        invFun := fun x => ⟨⟨x.1, by
          obtain ⟨q⟩ := ConnectedComponent.exact (mem_compVerts.mp x.2)
          exact hwalk_t q.reverse hvt⟩, by
          obtain ⟨q⟩ := ConnectedComponent.exact (mem_compVerts.mp x.2)
          exact mem_compVerts.mpr (ConnectedComponent.eq.mpr (lift_t q _))⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_rel_iff' := Iff.rfl }
    exact (isDeltaSpecial_congr e_ind).symm
  let S_G := (allComponents G).filter fun c : G.ConnectedComponent =>
    IsDeltaSpecial Δ (G.induce (compVerts G c : Set V))
  let S_s := (allComponents Gs).filter fun cs : Gs.ConnectedComponent =>
    IsDeltaSpecial Δ (Gs.induce (compVerts Gs cs : Set (s : Set V)))
  let S_t := (allComponents Gt).filter fun ct : Gt.ConnectedComponent =>
    IsDeltaSpecial Δ (Gt.induce (compVerts Gt ct : Set (t : Set V)))
  have hc_sum : (S_s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_t.map ⟨Sum.inr, Sum.inr_injective⟩).card =
      S_s.card + S_t.card := by
    rw [Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
    rw [Finset.disjoint_left]; rintro _ h1 h2
    obtain ⟨_, _, h1e⟩ := Finset.mem_map.mp h1
    obtain ⟨_, _, h2e⟩ := Finset.mem_map.mp h2
    exact absurd (h1e.trans h2e.symm) (by simp)
  have hbij : (S_s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S_t.map ⟨Sum.inr, Sum.inr_injective⟩).card =
      S_G.card := by
    refine Finset.card_bij (fun x _ => e x) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · rintro (cs | ct) hx
      · rw [Finset.mem_union, Finset.mem_map, Finset.mem_map] at hx
        rcases hx with ⟨cs', hcs', heq⟩ | ⟨ct', _, heq⟩
        · simp only [Function.Embedding.coeFn_mk, Sum.inl.injEq] at heq
          subst heq
          exact Finset.mem_filter.mpr ⟨mem_allComponents G _, (hspec_s cs').mpr (Finset.mem_filter.mp hcs').2⟩
        · simp at heq
      · rw [Finset.mem_union, Finset.mem_map, Finset.mem_map] at hx
        rcases hx with ⟨_, _, heq⟩ | ⟨ct', hct', heq⟩
        · simp at heq
        · simp only [Function.Embedding.coeFn_mk, Sum.inr.injEq] at heq
          subst heq
          exact Finset.mem_filter.mpr ⟨mem_allComponents G _, (hspec_t ct').mpr (Finset.mem_filter.mp hct').2⟩
    · intro c hc
      have hsp := (Finset.mem_filter.mp hc).2
      rcases h1 : e.symm c with cs | ct
      · have hc_eq : e (Sum.inl cs) = c := by rw [← h1]; exact e.apply_symm_apply c
        refine ⟨Sum.inl cs, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨cs, Finset.mem_filter.mpr
          ⟨mem_allComponents Gs cs, (hspec_s cs).mp (by have htc : toComp (Sum.inl cs) = c := hc_eq; rw [htc]; exact hsp)⟩, rfl⟩), hc_eq⟩
      · have hc_eq : e (Sum.inr ct) = c := by rw [← h1]; exact e.apply_symm_apply c
        refine ⟨Sum.inr ct, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ct, Finset.mem_filter.mpr
          ⟨mem_allComponents Gt ct, (hspec_t ct).mp (by have htc : toComp (Sum.inr ct) = c := hc_eq; rw [htc]; exact hsp)⟩, rfl⟩), hc_eq⟩
  rw [numSpecialComp_eq_filter_card G, numSpecialComp_eq_filter_card Gs, numSpecialComp_eq_filter_card Gt]
  exact hbij.symm.trans hc_sum

/-- If `G` is connected with max degree `≤ Δ` (`4 ≤ Δ`) and every vertex of degree `≥ 2`
has at least one degree-`1` neighbor, then for every `v : V`, `G - N[v]` has zero
non-trivial `Δ`-special components: `numSpecialComp Δ (G - N[v]) = isoCount (G - N[v])`. -/
theorem numSpecialComp_complClosedNbr_eq_isoCount {V : Type*} [Fintype V] [DecidableEq V]
    {Δ : ℕ} (hΔ : 4 ≤ Δ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hConn : G.Connected) (hMax : ∀ u : V, G.degree u ≤ Δ)
    (hHasDeg1 : ∀ u : V, 2 ≤ G.degree u → 1 ≤ deg1Count G u) (v : V) :
    let R : Set V := {u : V | u ≠ v ∧ ¬ G.Adj v u}
    numSpecialComp Δ (G.induce R) = isoCount (G.induce R) := by
  classical
  intro R
  let H := G.induce R
  apply le_antisymm _ (isoCount_le_numSpecialComp H)
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc_ge2, hC_sp⟩ := exists_nontrivial_special_comp_of_iso_lt H hlt
  let C := compVerts H c
  let CV : Finset V := C.image Subtype.val
  have hCV_sub : ∀ x ∈ CV, x ∈ R := fun x hx => by
    obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hx; exact x'.2
  have hCV_ne : CV.Nonempty := by
    obtain ⟨x₀, hx0⟩ := c.exists_rep
    exact ⟨x₀.1, Finset.mem_image.mpr ⟨x₀, mem_compVerts.mpr hx0, rfl⟩⟩
  have hCV_ne_univ : CV ≠ Finset.univ := fun heq => by
    have : v ∈ CV := heq ▸ Finset.mem_univ v
    exact (hCV_sub v this).1 rfl
  obtain ⟨x, hx_CV, y, hy_nCV, hxy⟩ : ∃ x ∈ CV, ∃ y ∉ CV, G.Adj x y := by
    obtain ⟨x₀, hx0⟩ := hCV_ne
    have hex : ∃ z : V, z ∉ CV := by
      by_contra hall
      push Not at hall
      exact hCV_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨z₀, hz0⟩ := hex
    obtain ⟨p⟩ := hConn.preconnected x₀ z₀
    have walk_exit : ∀ {a b : V} (q : G.Walk a b), a ∈ CV → b ∉ CV →
        ∃ x ∈ CV, ∃ y ∉ CV, G.Adj x y := by
      intro a b q
      induction q with
      | nil => intro ha hb; exact (hb ha).elim
      | @cons s t _ hst _ ih =>
        intro hs hb
        by_cases ht : t ∈ CV
        · exact ih ht hb
        · exact ⟨s, hs, t, ht, hst⟩
    exact walk_exit p hx0 hz0
  have hy_nR : y ∉ R := fun hyR => by
    obtain ⟨x', hx'_C, rfl⟩ := Finset.mem_image.mp hx_CV
    have hx'_hc : H.connectedComponentMk x' = c := mem_compVerts.mp hx'_C
    have hadj : H.Adj x' ⟨y, hyR⟩ := hxy
    have hy_C : ⟨y, hyR⟩ ∈ C :=
      mem_compVerts.mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hx'_hc)
    exact hy_nCV (Finset.mem_image.mpr ⟨⟨y, hyR⟩, hy_C, rfl⟩)
  have hy_in_Nv : G.Adj v y := by
    by_contra hnv
    by_cases hyv : y = v
    · exact (hCV_sub x hx_CV).2 (hyv ▸ hxy.symm)
    · exact hy_nR ⟨hyv, hnv⟩
  obtain ⟨x', hx'_C, hxx'⟩ := Finset.mem_image.mp hx_CV
  subst hxx'
  set HC := H.induce (C : Set R)
  change IsDeltaSpecial Δ HC at hC_sp
  have hHC_deg_lt : HC.degree ⟨x', hx'_C⟩ < Δ := by
    have hlt_G : HC.degree ⟨x', hx'_C⟩ < G.degree x'.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : (HC.neighborFinset ⟨x', hx'_C⟩).image (fun z => z.1.1) ⊆
          (G.neighborFinset x'.1).erase y := fun w hw => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        rw [SimpleGraph.mem_neighborFinset] at hz
        refine Finset.mem_erase.mpr ⟨fun hwy => hy_nR (hwy ▸ z.1.2),
          (SimpleGraph.mem_neighborFinset G x'.1 z.1.1).mpr hz⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Subtype.ext h)),
        Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G x'.1 y).mpr hxy)] at hc
      have hpos : 0 < (G.neighborFinset x'.1).card :=
        Finset.card_pos.mpr ⟨y, (SimpleGraph.mem_neighborFinset G x'.1 y).mpr hxy⟩
      omega
    have := hMax x'.1
    omega
  have hx_nC : ¬ InCycle HC ⟨x', hx'_C⟩ := fun hc => by
    have := hC_sp.2.1 ⟨x', hx'_C⟩ hc; omega
  have hx_C_deg_pos : 0 < HC.degree ⟨x', hx'_C⟩ := by
    have hc_ge2' : 1 < C.card := hc_ge2
    obtain ⟨w, hwC, hxw⟩ := Finset.exists_mem_ne hc_ge2' x'
    obtain ⟨p⟩ := hC_sp.1.preconnected ⟨x', hx'_C⟩ ⟨w, hwC⟩
    have extract_adj : ∀ {a b : (C : Set R)} (r : HC.Walk a b), a ≠ b → ∃ z, HC.Adj a z := by
      intro a b r hne
      cases r with
      | nil => exact (hne rfl).elim
      | @cons _ z _ haz _ => exact ⟨z, haz⟩
    obtain ⟨z, hxz⟩ := extract_adj p fun h => hxw (congrArg Subtype.val h).symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨z, (SimpleGraph.mem_neighborFinset HC ⟨x', hx'_C⟩ z).mpr hxz⟩
  have hx_G_deg2 : 2 ≤ G.degree x'.1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hx_C_deg_pos ⊢
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hx_C_deg_pos
    rw [SimpleGraph.mem_neighborFinset] at hz
    have hzy : z.1.1 ≠ y := fun h => hy_nR (h ▸ z.1.2)
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact two_le_degree_of_adj_ne hz hxy hzy
  have hdeg1_pos := hHasDeg1 x'.1 hx_G_deg2
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hdeg1_pos
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu
  rcases hu with ⟨hxu, hu1⟩
  by_cases huR : u ∈ R
  · have huC : ⟨u, huR⟩ ∈ C :=
      mem_compVerts.mpr ((ConnectedComponent.connectedComponentMk_eq_of_adj
        (show H.Adj x' ⟨u, huR⟩ from hxu)).symm.trans (mem_compVerts.mp hx'_C))
    have hadj_HC : HC.Adj ⟨x', hx'_C⟩ ⟨⟨u, huR⟩, huC⟩ := hxu
    rcases hC_sp.2.2.1 _ _ hadj_HC with hxc | huc
    · exact hx_nC hxc
    · have hD := hC_sp.2.1 ⟨⟨u, huR⟩, huC⟩ huc
      have hu_le : HC.degree ⟨⟨u, huR⟩, huC⟩ ≤ G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_injOn (fun z => z.1.1)
          (fun z hz => (SimpleGraph.mem_neighborFinset G u z.1.1).mpr
            ((SimpleGraph.mem_neighborFinset HC ⟨⟨u, huR⟩, huC⟩ z).mp hz))
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext h))
      omega
  · have huv : G.Adj v u := by
      by_contra hnv
      by_cases huv_eq : u = v
      · exact (hCV_sub x'.1 hx_CV).2 (huv_eq ▸ hxu.symm)
      · exact huR ⟨huv_eq, hnv⟩
    have hx_ne_v : x'.1 ≠ v := x'.2.1
    have h2 : 2 ≤ G.degree u := two_le_degree_of_adj_ne hxu.symm huv.symm hx_ne_v
    omega

end ComponentCounting

end IndepDomination
