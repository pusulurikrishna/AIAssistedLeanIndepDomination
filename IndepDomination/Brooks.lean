module

/-
Copyright (c) 2026 Krishna Pusuluri and AI Assistants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import IndepDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Brooks' Theorem and Independence Number Bound

This module proves Brooks' theorem for finite simple graphs (`Δ ≥ 3`): a connected finite
simple graph with maximum degree `≤ k` (`k ≥ 3`) that is not complete on `k + 1` vertices is
`k`-colorable. From this we deduce the independence-set lower bound used in Lemma 2.3
(`lem:all-d1`) of Cho–Kim–Kim–Oum (`arXiv:2202.09594`): if `G` has maximum degree `≤ k`
(`k ≥ 3`) and no connected component isomorphic to `K_{k+1}`, then `G` admits an independent set
`S` with `|V(G)| ≤ k * |S|`.

The proof follows Lovász (1975) using downward-closed distance-from-root greedy coloring on
induced subgraphs, cut-vertex decomposition, and minimal separator-side cherry selection in
2-connected regular non-complete graphs.
-/

open scoped Classical
open SimpleGraph Finset

namespace IndepDomination

section GreedyColoring

private lemma exists_color_not_in_image {V : Type*} [DecidableEq V] {k : ℕ}
    (s : Finset V) (col : V → Fin k) (hs : s.card < k) :
    ∃ c : Fin k, c ∉ s.image col := by
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ s.image col := fun c _ => h c
  have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Extend a proper partial `k`-coloring valid outside a peelable subset `B` into a full
proper `k`-coloring of `G`. -/
private theorem coloring_of_peelable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (P : Finset V → Prop)
    (hstep : ∀ B : Finset V, B.Nonempty → P B →
      ∃ v ∈ B, (G.neighborFinset v \ B).card < k ∧ P (B.erase v)) :
    ∀ (B : Finset V) (col : V → Fin k), P B →
      (∀ u ∉ B, ∀ w ∉ B, G.Adj u w → col u ≠ col w) →
      G.Colorable k := by
  intro B
  induction hcard : B.card using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    intro col hPB hvalid
    by_cases hB : B = ∅
    · subst hB
      refine ⟨Coloring.mk col fun {u w} hadj => hvalid u (by simp) w (by simp) hadj⟩
    · have hBne : B.Nonempty := Finset.ne_empty_iff_nonempty.mp hB
      obtain ⟨v, hvB, hdeg_lt, hPer⟩ := hstep B hBne hPB
      have hcard_er : (B.erase v).card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hvB
      obtain ⟨c, hc⟩ := exists_color_not_in_image (G.neighborFinset v \ B) col hdeg_lt
      let col' : V → Fin k := Function.update col v c
      refine ih (B.erase v).card hcard_er (B.erase v) rfl col' hPer ?_
      intro u hu w hw hadj
      simp only [Finset.mem_erase, not_and] at hu hw
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := hadj.ne'
        have hw_nB : w ∉ B := hw hwv
        simp only [col', Function.update_self, Function.update_of_ne hwv]
        intro hceq
        apply hc
        rw [Finset.mem_image]
        exact ⟨w, Finset.mem_sdiff.mpr ⟨(mem_nb (G := G)).mpr hadj, hw_nB⟩, hceq.symm⟩
      · by_cases hwv : w = v
        · subst hwv
          have hu_nB : u ∉ B := hu huv
          simp only [col', Function.update_self, Function.update_of_ne huv]
          intro hceq
          apply hc
          rw [Finset.mem_image]
          exact ⟨u, Finset.mem_sdiff.mpr ⟨(mem_nb (G := G)).mpr hadj.symm, hu_nB⟩, hceq⟩
        · have hu_nB : u ∉ B := hu huv
          have hw_nB : w ∉ B := hw hwv
          simp only [col', Function.update_of_ne huv, Function.update_of_ne hwv]
          exact hvalid u hu_nB w hw_nB hadj

/-- Every vertex different from `r` in a connected graph has a neighbor strictly closer to `r`. -/
private lemma exists_adj_dist_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hConn : G.Connected) (r v : V) (hv : v ≠ r) :
    ∃ w : V, G.Adj v w ∧ G.dist r w < G.dist r v := by
  obtain ⟨p, -, hplen⟩ := hConn.exists_path_of_dist v r
  have hnp : ¬ p.Nil := fun hnil => hv (by cases hnil; rfl)
  refine ⟨p.snd, p.adj_snd hnp, ?_⟩
  have h1 : G.dist r v = p.length := by rw [dist_comm]; exact hplen.symm
  have h2 : G.dist r p.snd ≤ p.tail.length := by
    rw [dist_comm]; exact dist_le p.tail
  have h3 := p.length_tail_add_one hnp
  omega

/-- A connected graph on `V` with `∀ v, G.degree v ≤ k` (`k > 0`) and some vertex `r` with
`G.degree r < k` is `k`-colorable. -/
theorem colorable_of_connected_deg_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hConn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ k)
    (r : V) (hr : G.degree r < k) :
    G.Colorable k := by
  let P : Finset V → Prop := fun B =>
    ∀ u ∈ B, ∀ w : V, G.dist r w < G.dist r u → w ∈ B
  have hk_col : Fin k := ⟨0, hk⟩
  refine coloring_of_peelable G P ?_ Finset.univ (fun _ => hk_col)
    (fun _ _ _ _ => Finset.mem_univ _) (fun u hu => by simp at hu)
  intro B hBne hPB
  obtain ⟨v, hvB, hvmax⟩ := B.exists_max_image (fun x => G.dist r x) hBne
  have hPer : P (B.erase v) := by
    intro u hu w hw
    have huB := Finset.erase_subset v B hu
    have hwB := hPB u huB w hw
    have hw_ne_v : w ≠ v := by
      intro hweq
      subst hweq
      have hle := hvmax u huB
      omega
    exact Finset.mem_erase.mpr ⟨hw_ne_v, hwB⟩
  refine ⟨v, hvB, ?_, hPer⟩
  by_cases hvr : v = r
  · subst hvr
    have hsub : G.neighborFinset v \ B ⊆ G.neighborFinset v := Finset.sdiff_subset
    have hcle := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hcle
    exact lt_of_le_of_lt hcle hr
  · obtain ⟨w, hvw, hwdist⟩ := exists_adj_dist_lt G hConn r v hvr
    have hwB : w ∈ B := hPB v hvB w hwdist
    have hsub : G.neighborFinset v \ B ⊆ (G.neighborFinset v).erase w := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      exact Finset.mem_erase.mpr ⟨fun hzw => hz.2 (hzw ▸ hwB), hz.1⟩
    have hcle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((mem_nb (G := G)).mpr hvw),
      SimpleGraph.card_neighborFinset_eq_degree] at hcle
    have hvdeg := hdeg v
    omega

/-- **Cherry Coloring Lemma (Lovász 1975)**: If `G` has `∀ v, G.degree v ≤ k` (`k ≥ 2`),
there exist `x, y, z` with `G.Adj x y`, `G.Adj x z`, `¬ G.Adj y z`, `y ≠ z`, and
`G - {y, z}` is connected, then `G.Colorable k`. -/
theorem colorable_of_cherry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hdeg : ∀ v : V, G.degree v ≤ k)
    (x y z : V) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz_nadj : ¬ G.Adj y z) (hyz_ne : y ≠ z)
    (hH_conn : (G.induce ({v : V | v ≠ y ∧ v ≠ z} : Set V)).Connected) :
    G.Colorable k := by
  let S : Set V := {v : V | v ≠ y ∧ v ≠ z}
  let H : SimpleGraph S := G.induce S
  have hxS : x ∈ S := ⟨hxy.ne, hxz.ne⟩
  let xH : S := ⟨x, hxS⟩
  let B0 : Finset V := Finset.univ.filter fun v => v ≠ y ∧ v ≠ z
  have hB0_eq : ∀ {v : V}, v ∈ B0 ↔ v ≠ y ∧ v ≠ z := by
    intro v; simp [B0]
  let P : Finset V → Prop := fun B =>
    B ⊆ B0 ∧ x ∈ B ∧
      ∀ (u : S) (w : S), u.1 ∈ B → H.dist xH w < H.dist xH u → w.1 ∈ B
  have h0 : Fin k := ⟨0, by omega⟩
  have hP0 : P B0 := ⟨Subset.rfl, hB0_eq.mpr hxS, fun _ w _ _ => hB0_eq.mpr w.2⟩
  have hpeel : ∀ (B : Finset V) (col : V → Fin k), P B →
      (∀ u ∉ B, ∀ w ∉ B, G.Adj u w → col u ≠ col w) →
      (col y = h0 ∧ col z = h0) →
      G.Colorable k := by
    intro B
    induction hcard : B.card using Nat.strong_induction_on generalizing B with
    | ind n ih =>
      intro col ⟨hsubB, hxB, hdown⟩ hvalid ⟨hcy, hcz⟩
      by_cases hBx : B = {x}
      · have himg_lt : ((G.neighborFinset x).image col).card < k := by
          have hz_mem : z ∈ G.neighborFinset x := (mem_nb (G := G)).mpr hxz
          have hy_mem : y ∈ (G.neighborFinset x).erase z :=
            Finset.mem_erase.mpr ⟨hyz_ne, (mem_nb (G := G)).mpr hxy⟩
          have himg_eq :
              (G.neighborFinset x).image col = ((G.neighborFinset x).erase z).image col := by
            apply Finset.Subset.antisymm
            · intro c hc
              rw [Finset.mem_image] at hc ⊢
              obtain ⟨w, hw, rfl⟩ := hc
              by_cases hwz : w = z
              · subst hwz; exact ⟨y, hy_mem, by rw [hcy, hcz]⟩
              · exact ⟨w, Finset.mem_erase.mpr ⟨hwz, hw⟩, rfl⟩
            · exact Finset.image_subset_image (Finset.erase_subset _ _)
          rw [himg_eq]
          have h1 := Finset.card_image_le (s := (G.neighborFinset x).erase z) (f := col)
          rw [Finset.card_erase_of_mem hz_mem, SimpleGraph.card_neighborFinset_eq_degree] at h1
          have hdx := hdeg x
          omega
        have hnot_c : ∃ c : Fin k, c ∉ (G.neighborFinset x).image col := by
          by_contra h
          push Not at h
          have hsub : (Finset.univ : Finset (Fin k)) ⊆ (G.neighborFinset x).image col := fun c _ => h c
          have hc := Finset.card_le_card hsub
          rw [Finset.card_univ, Fintype.card_fin] at hc
          omega
        obtain ⟨c, hc⟩ := hnot_c
        refine ⟨Coloring.mk (Function.update col x c) fun {u w} hadj => ?_⟩
        by_cases hux : u = x
        · subst hux
          have hwu : w ≠ u := hadj.ne'
          simp only [Function.update_self, Function.update_of_ne hwu]
          intro heq
          exact hc (Finset.mem_image.mpr ⟨w, (mem_nb (G := G)).mpr hadj, heq.symm⟩)
        · by_cases hwx : w = x
          · subst hwx
            simp only [Function.update_self, Function.update_of_ne hux]
            intro heq
            exact hc (Finset.mem_image.mpr ⟨u, (mem_nb (G := G)).mpr hadj.symm, heq⟩)
          · have huB : u ∉ B := by rw [hBx, Finset.mem_singleton]; exact hux
            have hwB : w ∉ B := by rw [hBx, Finset.mem_singleton]; exact hwx
            simp only [Function.update_of_ne hux, Function.update_of_ne hwx]
            exact hvalid u huB w hwB hadj
      · have hBne : B.Nonempty := ⟨x, hxB⟩
        let d : V → ℕ := fun v => if hv : v ∈ S then H.dist xH ⟨v, hv⟩ else 0
        obtain ⟨v, hvB, hvmax⟩ := B.exists_max_image d hBne
        have hvS : v ∈ S := hB0_eq.mp (hsubB hvB)
        have hv_ne_x : v ≠ x := by
          intro hvx
          apply hBx
          ext u
          rw [Finset.mem_singleton]
          constructor
          · intro huB
            have huS : u ∈ S := hB0_eq.mp (hsubB huB)
            have hle := hvmax u huB
            have hd1 : d u = H.dist xH ⟨u, huS⟩ := by simp [d, huS]
            have hd2 : d v = H.dist xH ⟨v, hvS⟩ := by simp [d, hvS]
            have hxH : (⟨v, hvS⟩ : S) = xH := Subtype.ext hvx
            rw [hd1, hd2, hxH, SimpleGraph.dist_self] at hle
            have h0d : H.dist xH ⟨u, huS⟩ = 0 := by omega
            have heq := (SimpleGraph.Connected.dist_eq_zero_iff hH_conn).mp h0d
            exact congrArg Subtype.val heq.symm
          · intro rfl; exact hxB
        have hvH_ne : (⟨v, hvS⟩ : S) ≠ xH := fun h => hv_ne_x (congrArg Subtype.val h)
        obtain ⟨wH, hvwH, hwdist⟩ := exists_adj_dist_lt H hH_conn xH ⟨v, hvS⟩ hvH_ne
        have hwB : wH.1 ∈ B := hdown ⟨v, hvS⟩ wH hvB hwdist
        have hdeg_lt : (G.neighborFinset v \ B).card < k := by
          have hsub : G.neighborFinset v \ B ⊆ (G.neighborFinset v).erase wH.1 := by
            intro u hu
            rw [Finset.mem_sdiff] at hu
            exact Finset.mem_erase.mpr ⟨fun heq => hu.2 (heq ▸ hwB), hu.1⟩
          have h1 := Finset.card_le_card hsub
          have hadjvw : G.Adj v wH.1 := hvwH
          rw [Finset.card_erase_of_mem ((mem_nb (G := G)).mpr hadjvw),
            SimpleGraph.card_neighborFinset_eq_degree] at h1
          have hvdeg := hdeg v
          omega
        obtain ⟨c, hc⟩ := exists_color_not_in_image (G.neighborFinset v \ B) col hdeg_lt
        let col' : V → Fin k := Function.update col v c
        have hvy : v ≠ y := hvS.1
        have hvz : v ≠ z := hvS.2
        have hcard_er : (B.erase v).card < n := by
          rw [← hcard]; exact Finset.card_erase_lt_of_mem hvB
        have hPer : P (B.erase v) := by
          refine ⟨(Finset.erase_subset _ _).trans hsubB,
            Finset.mem_erase.mpr ⟨hv_ne_x.symm, hxB⟩, ?_⟩
          intro u w hu hw
          have huB := Finset.erase_subset v B hu
          have hwB' := hdown u w huB hw
          have hw_ne_v : w.1 ≠ v := by
            intro hweq
            have hle := hvmax u.1 huB
            have hd1 : d u.1 = H.dist xH u := by simp [d, u.2]
            have hd2 : d v = H.dist xH ⟨v, hvS⟩ := by simp [d, hvS]
            rw [hd1, hd2] at hle
            have hw' : w = ⟨v, hvS⟩ := Subtype.ext hweq
            rw [hw'] at hw
            omega
          exact Finset.mem_erase.mpr ⟨hw_ne_v, hwB'⟩
        refine ih (B.erase v).card hcard_er (B.erase v) rfl col' hPer ?_
          ⟨by simp [col', hvy.symm, hcy], by simp [col', hvz.symm, hcz]⟩
        intro u hu w hw hadj
        simp only [Finset.mem_erase, not_and] at hu hw
        by_cases huv : u = v
        · subst huv
          have hwv : w ≠ u := hadj.ne'
          simp only [col', Function.update_self, Function.update_of_ne hwv]
          intro heq
          exact hc (Finset.mem_image.mpr
            ⟨w, Finset.mem_sdiff.mpr ⟨(mem_nb (G := G)).mpr hadj, hw hwv⟩, heq.symm⟩)
        · by_cases hwv : w = v
          · subst hwv
            simp only [col', Function.update_self, Function.update_of_ne huv]
            intro heq
            exact hc (Finset.mem_image.mpr
              ⟨u, Finset.mem_sdiff.mpr ⟨(mem_nb (G := G)).mpr hadj.symm, hu huv⟩, heq⟩)
          · simp only [col', Function.update_of_ne huv, Function.update_of_ne hwv]
            exact hvalid u (hu huv) w (hw hwv) hadj
  refine hpeel B0 (fun _ => h0) hP0 ?_ ⟨rfl, rfl⟩
  intro u hu w hw hadj
  rw [hB0_eq] at hu hw
  push Not at hu hw
  have hu_eq : u = y ∨ u = z := Classical.or_iff_not_imp_left.mpr hu
  have hw_eq : w = y ∨ w = z := Classical.or_iff_not_imp_left.mpr hw
  rcases hu_eq with rfl | rfl <;> rcases hw_eq with rfl | rfl
  · exact (G.ne_of_adj hadj rfl).elim
  · exact (hyz_nadj hadj).elim
  · exact (hyz_nadj hadj.symm).elim
  · exact (G.ne_of_adj hadj rfl).elim

end GreedyColoring

section CutAndCherry

/-- Any nonempty vertex subset `C` separated from `V \ (C ∪ {a})` by a single vertex `a` in a
connected graph `G` contains a neighbor of `a`. -/
lemma exists_adj_in_cut_side {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hConn : G.Connected)
    (a : V) (C : Finset V) (hCne : C.Nonempty) (haC : a ∉ C)
    (hclosed : ∀ u ∈ C, ∀ v : V, v ≠ a → G.Adj u v → v ∈ C) :
    ∃ u ∈ C, G.Adj a u := by
  obtain ⟨u₀, hu₀⟩ := hCne
  obtain ⟨p⟩ := hConn.preconnected u₀ a
  have hrec : ∀ {s t : V} (q : G.Walk s t), s ∈ C → t ∉ C → ∃ u ∈ C, G.Adj a u := by
    intro s t q hs ht
    induction q with
    | nil => exact (ht hs).elim
    | @cons x y _ hxy _ ihq =>
      by_cases hyC : y ∈ C
      · exact ihq hyC ht
      · by_cases hya : y = a
        · subst hya; exact ⟨x, hs, hxy.symm⟩
        · exact (hyC (hclosed x hs y hya hxy)).elim
  exact hrec p hu₀ haC

/-- Shortcut a walk inside `T` so that it stays inside `S ⊆ T`, whenever all edges between `S`
and `T \ S` are incident with a single portal vertex `w ∈ S`. -/
lemma reachable_induce_of_portal {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S T : Finset V) (w : V)
    (_hST : S ⊆ T) (hwS : w ∈ S)
    (hportal : ∀ a ∈ T, a ∉ S → ∀ b ∈ S, G.Adj a b → b = w) :
    ∀ {n : ℕ} {s t : (T : Set V)} (q : (G.induce (T : Set V)).Walk s t),
      q.length ≤ n → (hs : s.1 ∈ S) → (ht : t.1 ∈ S) →
      (G.induce (S : Set V)).Reachable ⟨s.1, hs⟩ ⟨t.1, ht⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro s t q hlen hsS htS
    rcases q with _ | @⟨s, s₁, t, hss1, q'⟩
    · exact Reachable.refl _
    · by_cases hs1S : s₁.1 ∈ S
      · have h1 : (G.induce (S : Set V)).Adj ⟨s.1, hsS⟩ ⟨s₁.1, hs1S⟩ := hss1
        have hrec := ih q'.length (by simp only [Walk.length_cons] at hlen; omega)
          q' (le_refl _) hs1S htS
        exact h1.reachable.trans hrec
      · have hsw : s.1 = w := hportal s₁.1 s₁.2 hs1S s.1 hsS hss1.symm
        have hfind : ∀ {u v : (T : Set V)} (p : (G.induce (T : Set V)).Walk u v),
            u.1 ∉ S → v.1 ∈ S →
            ∃ wT : (T : Set V), wT.1 = w ∧
              ∃ p' : (G.induce (T : Set V)).Walk wT v, p'.length ≤ p.length := by
          intro u v p huS hvS
          induction p with
          | nil => exact (huS hvS).elim
          | @cons a b c hab p' ihp =>
            by_cases hbS : b.1 ∈ S
            · have hbw : b.1 = w := hportal a.1 a.2 huS b.1 hbS hab
              exact ⟨b, hbw, p', by simp⟩
            · obtain ⟨wT, hwT, p'', hp''⟩ := ihp hbS hvS
              exact ⟨wT, hwT, p'', by simp only [Walk.length_cons]; omega⟩
        obtain ⟨wT, hwT, p', hp'len⟩ := hfind q' hs1S htS
        have hlt : p'.length < m := by simp only [Walk.length_cons] at hlen; omega
        have hrec := ih p'.length hlt p' (le_refl _) (hwT.symm ▸ hwS) htS
        have hseq : (⟨s.1, hsS⟩ : (S : Set V)) = ⟨wT.1, hwT.symm ▸ hwS⟩ := Subtype.ext (hsw.trans hwT.symm)
        rw [hseq]; exact hrec

/-- Lifting a walk inside `A : Finset V` to any superset `T : Finset V` (`A ⊆ T`). -/
lemma reachable_induce_mono {V : Type*}
    (G : SimpleGraph V) {A T : Finset V} (hAT : A ⊆ T)
    {s t : V} (hs : s ∈ A) (ht : t ∈ A)
    (hr : (G.induce (A : Set V)).Reachable ⟨s, hs⟩ ⟨t, ht⟩) :
    (G.induce (T : Set V)).Reachable ⟨s, hAT hs⟩ ⟨t, hAT ht⟩ := by
  obtain ⟨p⟩ := hr
  exact ⟨p.map ({ toFun := fun x => ⟨x.1, hAT x.2⟩, map_rel' := fun h => h } :
    G.induce (A : Set V) →g G.induce (T : Set V))⟩

/-- If `G` has a cut-vertex `a` (`¬ (G - {a}).Connected` while `∃ b, b ≠ a`) and `∀ v, G.degree v ≤ k`
(`0 < k`), then `G.Colorable k`. -/
private theorem colorable_of_cutVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 0 < k)
    (hConn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ k)
    (a : V) (hExNe : ∃ b : V, b ≠ a)
    (hCut : ¬ (G.induce ({v : V | v ≠ a} : Set V)).Connected) :
    G.Colorable k := by
  let S : Set V := {v : V | v ≠ a}
  let Ha : SimpleGraph S := G.induce S
  obtain ⟨b₀, hb₀⟩ := hExNe
  have hHa_ne : Nonempty S := ⟨⟨b₀, hb₀⟩⟩
  have htwo_comp : ∀ c : Ha.ConnectedComponent, ∃ c' : Ha.ConnectedComponent, c' ≠ c := by
    intro c
    by_contra hnone
    push Not at hnone
    apply hCut
    exact
      { preconnected := fun u v => ConnectedComponent.exact ((hnone _).trans (hnone _).symm)
        nonempty := hHa_ne }
  have hcomp_col : ∀ c : Ha.ConnectedComponent,
      ∃ f : V → Fin k,
        f a = ⟨0, hk⟩ ∧
        ∀ u v : V,
          (u = a ∨ ∃ h : u ≠ a, Ha.connectedComponentMk ⟨u, h⟩ = c) →
          (v = a ∨ ∃ h : v ≠ a, Ha.connectedComponentMk ⟨v, h⟩ = c) →
          G.Adj u v → f u ≠ f v := by
    intro c
    let Cfin : Finset V := Finset.univ.filter fun v =>
      ∃ h : v ≠ a, Ha.connectedComponentMk ⟨v, h⟩ = c
    have hCne : Cfin.Nonempty := by
      obtain ⟨u, hu⟩ := c.exists_rep
      exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hu⟩⟩
    have haC : a ∉ Cfin := by simp [Cfin]
    have hCclosed : ∀ u ∈ Cfin, ∀ v : V, v ≠ a → G.Adj u v → v ∈ Cfin := by
      intro u hu v hva huv
      obtain ⟨hu_ne, hu_c⟩ := (Finset.mem_filter.mp hu).2
      have hadj : Ha.Adj ⟨u, hu_ne⟩ ⟨v, hva⟩ := huv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva,
        (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hu_c⟩
    obtain ⟨u_c, hu_c_mem, hau_c⟩ := exists_adj_in_cut_side G hConn a Cfin hCne haC hCclosed
    obtain ⟨c', hc'_ne⟩ := htwo_comp c
    let C'fin : Finset V := Finset.univ.filter fun v =>
      ∃ h : v ≠ a, Ha.connectedComponentMk ⟨v, h⟩ = c'
    have hC'ne : C'fin.Nonempty := by
      obtain ⟨u, hu⟩ := c'.exists_rep
      exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2, hu⟩⟩
    have haC' : a ∉ C'fin := by simp [C'fin]
    have hC'closed : ∀ u ∈ C'fin, ∀ v : V, v ≠ a → G.Adj u v → v ∈ C'fin := by
      intro u hu v hva huv
      obtain ⟨hu_ne, hu_c⟩ := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva,
        (ConnectedComponent.connectedComponentMk_eq_of_adj (show Ha.Adj ⟨u, hu_ne⟩ ⟨v, hva⟩ from huv)).symm.trans hu_c⟩
    obtain ⟨u', hu'_mem, hau'⟩ := exists_adj_in_cut_side G hConn a C'fin hC'ne haC' hC'closed
    let Vc : Set V := {v : V | v = a ∨ ∃ h : v ≠ a, Ha.connectedComponentMk ⟨v, h⟩ = c}
    let Gc : SimpleGraph Vc := G.induce Vc
    have haVc : a ∈ Vc := Or.inl rfl
    have hGc_conn : Gc.Connected := by
      have hreach_a : ∀ v : Vc, Gc.Reachable v ⟨a, haVc⟩ := by
        rintro ⟨v, hv⟩
        rcases hv with rfl | ⟨hv_ne, hv_c⟩
        · exact Reachable.refl _
        · obtain ⟨hu_ne, hu_c⟩ := (Finset.mem_filter.mp hu_c_mem).2
          have hHa_reach : Ha.Reachable ⟨v, hv_ne⟩ ⟨u_c, hu_ne⟩ :=
            ConnectedComponent.exact (hv_c.trans hu_c.symm)
          obtain ⟨p⟩ := hHa_reach
          have lift_p : ∀ {s t : S} (q : Ha.Walk s t)
              (hs : Ha.connectedComponentMk s = c)
              (ht : Ha.connectedComponentMk t = c),
              Gc.Reachable ⟨s.1, Or.inr ⟨s.2, hs⟩⟩ ⟨t.1, Or.inr ⟨t.2, ht⟩⟩ := by
            intro s t q
            induction q with
            | nil =>
              intro hs ht
              have hst : (⟨_, Or.inr ⟨_, hs⟩⟩ : Vc) = ⟨_, Or.inr ⟨_, ht⟩⟩ := rfl
              rw [hst]
            | @cons x y z hxy _ ihq =>
              intro hx hz
              have hyc : Ha.connectedComponentMk y = c :=
                (ConnectedComponent.connectedComponentMk_eq_of_adj hxy).symm.trans hx
              exact (show Gc.Adj ⟨x.1, Or.inr ⟨x.2, hx⟩⟩ ⟨y.1, Or.inr ⟨y.2, hyc⟩⟩ from hxy).reachable.trans
                (ihq hyc hz)
          have r1 := lift_p p hv_c hu_c
          have r2 : Gc.Adj ⟨u_c, Or.inr ⟨hu_ne, hu_c⟩⟩ ⟨a, haVc⟩ := hau_c.symm
          exact r1.trans r2.reachable
      exact
        { preconnected := fun u v => (hreach_a u).trans (hreach_a v).symm
          nonempty := ⟨⟨a, haVc⟩⟩ }
    have hu'_not_Vc : u' ∉ Vc := by
      rintro (rfl | ⟨hu'_ne, hu'_c⟩)
      · exact hau'.ne rfl
      · obtain ⟨_, hu'_c'⟩ := (Finset.mem_filter.mp hu'_mem).2
        exact hc'_ne (hu'_c'.symm.trans hu'_c)
    have hGc_deg : ∀ v : Vc, Gc.degree v ≤ k := fun v => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      calc (Gc.neighborFinset v).card
          ≤ (G.neighborFinset v.1).card :=
            Finset.card_le_card_of_injOn Subtype.val
              (fun w hw => (mem_nb (G := G)).mpr (show G.Adj v.1 w.1 from (mem_nb (G := Gc)).mp hw))
              (fun _ _ _ _ h => Subtype.ext h)
        _ ≤ k := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v.1
    have hGc_deg_a : Gc.degree ⟨a, haVc⟩ < k := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : (Gc.neighborFinset ⟨a, haVc⟩).image Subtype.val ⊆
          (G.neighborFinset a).erase u' := by
        intro w hw
        rw [Finset.mem_image] at hw
        obtain ⟨w', hw', rfl⟩ := hw
        exact Finset.mem_erase.mpr
          ⟨fun heq => hu'_not_Vc (heq ▸ w'.2),
           (mem_nb (G := G)).mpr (show G.Adj a w'.1 from (mem_nb (G := Gc)).mp hw')⟩
      have hc1 := Finset.card_le_card hsub
      have hcard_img : ((Gc.neighborFinset ⟨a, haVc⟩).image Subtype.val).card =
          (Gc.neighborFinset ⟨a, haVc⟩).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hcard_er : ((G.neighborFinset a).erase u').card = G.degree a - 1 := by
        rw [Finset.card_erase_of_mem ((mem_nb (G := G)).mpr hau'),
          SimpleGraph.card_neighborFinset_eq_degree]
      have hda := hdeg a
      omega
    obtain ⟨col⟩ := colorable_of_connected_deg_lt Gc hk hGc_conn hGc_deg ⟨a, haVc⟩ hGc_deg_a
    let zero : Fin k := ⟨0, hk⟩
    let σ := Equiv.swap (col ⟨a, haVc⟩) zero
    let f : V → Fin k := fun v =>
      if hv : v ∈ Vc then σ (col ⟨v, hv⟩) else zero
    refine ⟨f, by simp [f, haVc, σ, zero], fun u v hu hv huv => ?_⟩
    have h1 := col.valid (show Gc.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    have hu' : u ∈ Vc := hu
    have hv' : v ∈ Vc := hv
    simpa [f, hu', hv'] using h1
  choose col_of hcol_a hcol_valid using hcomp_col
  let zero : Fin k := ⟨0, hk⟩
  let col : V → Fin k := fun v =>
    if hv : v = a then zero else col_of (Ha.connectedComponentMk ⟨v, hv⟩) v
  refine ⟨Coloring.mk col fun {u v} huv => ?_⟩
  by_cases hua : u = a
  · subst hua
    have hva : v ≠ u := huv.ne'
    simp only [col, ↓reduceDIte, hva]
    dsimp [zero]
    rw [← hcol_a (Ha.connectedComponentMk ⟨v, hva⟩)]
    exact hcol_valid (Ha.connectedComponentMk ⟨v, hva⟩) u v
      (Or.inl rfl) (Or.inr ⟨hva, rfl⟩) huv
  · by_cases hva : v = a
    · subst hva
      simp only [col, hua, ↓reduceDIte]
      dsimp [zero]
      rw [← hcol_a (Ha.connectedComponentMk ⟨u, hua⟩)]
      exact hcol_valid (Ha.connectedComponentMk ⟨u, hua⟩) u v
        (Or.inr ⟨hua, rfl⟩) (Or.inl rfl) huv
    · have hc_eq : Ha.connectedComponentMk ⟨u, hua⟩ = Ha.connectedComponentMk ⟨v, hva⟩ :=
        ConnectedComponent.connectedComponentMk_eq_of_adj huv
      simp only [col, hua, hva, ↓reduceDIte, hc_eq]
      exact hcol_valid (Ha.connectedComponentMk ⟨v, hva⟩) u v
        (Or.inr ⟨hua, hc_eq⟩) (Or.inr ⟨hva, rfl⟩) huv

/-- A `k`-regular (`3 ≤ k`), `2`-connected, non-complete graph contains a cherry `(x, y, z)`
such that `G - {y, z}` is connected. -/
private theorem exists_cherry_of_twoConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hConn : G.Connected) (hdeg : ∀ v : V, G.degree v = k)
    (h2Conn : ∀ a : V, (G.induce ({v : V | v ≠ a} : Set V)).Connected)
    (hNotComp : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b) :
    ∃ x y z : V, G.Adj x y ∧ G.Adj x z ∧ ¬ G.Adj y z ∧ y ≠ z ∧
      (G.induce ({v : V | v ≠ y ∧ v ≠ z} : Set V)).Connected := by
  obtain ⟨u⟩ := hConn.nonempty
  by_cases h3u : ∀ w : V, w ≠ u → (G.induce ({v : V | v ≠ u ∧ v ≠ w} : Set V)).Connected
  · -- Subcase A: `G - u` is 2-connected. Find `b ≠ u` non-adjacent to `u`, then walk from `u` to `b`.
    have hExNonAdj : ∃ b : V, b ≠ u ∧ ¬ G.Adj u b := by
      by_contra hAll
      push Not at hAll
      have hcardV : Fintype.card V = k + 1 := by
        have huniv : Finset.univ.erase u = G.neighborFinset u := by
          ext w
          rw [Finset.mem_erase, mem_nb]
          exact ⟨fun ⟨hwu, _⟩ => hAll w hwu, fun hadj => ⟨hadj.ne', Finset.mem_univ _⟩⟩
        have h1 := congrArg Finset.card huniv
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
          SimpleGraph.card_neighborFinset_eq_degree, hdeg u] at h1
        omega
      obtain ⟨a, b, hab, hnab⟩ := hNotComp
      have hadj_a : G.neighborFinset a = Finset.univ.erase a := by
        refine Finset.eq_of_subset_of_card_le
          (fun w hw => Finset.mem_erase.mpr ⟨((mem_nb (G := G)).mp hw).ne', Finset.mem_univ _⟩) ?_
        rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          SimpleGraph.card_neighborFinset_eq_degree, hdeg a]
        omega
      have hb_mem : b ∈ G.neighborFinset a := by
        rw [hadj_a]; exact Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
      exact hnab ((mem_nb (G := G)).mp hb_mem)
    obtain ⟨b, hbu, hub_nadj⟩ := hExNonAdj
    obtain ⟨p⟩ := hConn.preconnected u b
    have hrec : ∀ {s t : V} (q : G.Walk s t),
        t ≠ u → ¬ G.Adj u t → (s = u ∨ G.Adj u s) →
        ∃ x z : V, G.Adj x u ∧ G.Adj x z ∧ ¬ G.Adj u z ∧ u ≠ z := by
      intro s t q
      induction q with
      | nil =>
        intro htu hnut hs
        rcases hs with rfl | hadj
        · exact (htu rfl).elim
        · exact (hnut hadj).elim
      | @cons s y t hsy _ ihq =>
        intro htu hnut hs
        by_cases hyu : y = u
        · exact ihq htu hnut (Or.inl hyu)
        · by_cases huy : G.Adj u y
          · exact ihq htu hnut (Or.inr huy)
          · rcases hs with rfl | hus
            · exact (huy hsy).elim
            · exact ⟨s, y, hus.symm, hsy, huy, Ne.symm hyu⟩
    obtain ⟨x, z, hxu, hxz, hnuz, huz_ne⟩ := hrec p hbu hub_nadj (Or.inl rfl)
    exact ⟨x, u, z, hxu, hxz, hnuz, huz_ne, h3u z huz_ne.symm⟩
  · -- Subcase B: `G - u` has a cut-vertex `w0`. Choose minimal separator sides `B₁` and `B₂`.
    push Not at h3u
    obtain ⟨w0, hw0_ne, hw0_cut⟩ := h3u
    let CutSide : V → Finset V → Prop := fun w B =>
      w ≠ u ∧ u ∉ B ∧ w ∉ B ∧ B.Nonempty ∧ (∃ v, v ≠ u ∧ v ≠ w ∧ v ∉ B) ∧
        (∀ a ∈ B, ∀ b, b ≠ u → b ≠ w → G.Adj a b → b ∈ B)
    have hcard_ge4 : 4 ≤ Fintype.card V := by
      have h1 : k = (G.neighborFinset u).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg u]
      have h2 := Finset.card_le_univ (G.neighborFinset u)
      have hu_nmem : u ∉ G.neighborFinset u := fun h => G.ne_of_adj ((mem_nb (G := G)).mp h) rfl
      have hsub : insert u (G.neighborFinset u) ⊆ Finset.univ := Finset.subset_univ _
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_nmem, Finset.card_univ, ← h1] at hc
      omega
    have hcut_ex : ∃ (w : V) (B : Finset V), CutSide w B := by
      let S0 : Set V := {v : V | v ≠ u ∧ v ≠ w0}
      let H0 : SimpleGraph S0 := G.induce S0
      have hS0_ne : Nonempty S0 := by
        let F0 : Finset V := Finset.univ.filter fun v => v ≠ u ∧ v ≠ w0
        have hsub : Finset.univ ⊆ F0 ∪ {u, w0} := fun v _ => by
          simp only [F0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          tauto
        have hc : Fintype.card V ≤ F0.card + 2 := by
          calc Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
            _ ≤ (F0 ∪ {u, w0}).card := Finset.card_le_card hsub
            _ ≤ F0.card + ({u, w0} : Finset V).card := Finset.card_union_le _ _
            _ ≤ F0.card + 2 := Nat.add_le_add_left (Finset.card_le_two) _
        have hF0_pos : 0 < F0.card := by omega
        obtain ⟨v, hv⟩ := Finset.card_pos.mp hF0_pos
        exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩⟩
      obtain ⟨s0⟩ := hS0_ne
      let c0 := H0.connectedComponentMk s0
      let B0 : Finset V := Finset.univ.filter fun v =>
        ∃ h : v ≠ u ∧ v ≠ w0, H0.connectedComponentMk ⟨v, h⟩ = c0
      have hB0_ne : B0.Nonempty := ⟨s0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s0.2, rfl⟩⟩
      have hB0_out : ∃ v, v ≠ u ∧ v ≠ w0 ∧ v ∉ B0 := by
        by_contra hnone
        push Not at hnone
        apply hw0_cut
        have hall : ∀ s : S0, H0.connectedComponentMk s = c0 := fun s => by
          by_contra hne
          have hs_mem : s.1 ∈ B0 := hnone s.1 s.2.1 s.2.2
          obtain ⟨_, hs_c⟩ := (Finset.mem_filter.mp hs_mem).2
          exact hne hs_c
        exact
          { preconnected := fun x y => ConnectedComponent.exact ((hall x).trans (hall y).symm)
            nonempty := ⟨s0⟩ }
      refine ⟨w0, B0, hw0_ne, ?_, ?_, hB0_ne, hB0_out, ?_⟩
      · simp [B0]
      · simp [B0]
      · intro a ha b hbu hbw hab
        obtain ⟨ha_h, ha_c⟩ := (Finset.mem_filter.mp ha).2
        have hadj : H0.Adj ⟨a, ha_h⟩ ⟨b, hbu, hbw⟩ := hab
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hbu, hbw⟩,
          (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans ha_c⟩
    let cands1 : Finset (Finset V) := Finset.univ.filter fun B => ∃ w, CutSide w B
    have hcands1_ne : cands1.Nonempty := by
      obtain ⟨w, B, hCut⟩ := hcut_ex
      exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hCut⟩⟩
    obtain ⟨B₁, hB1_mem, hB1_min⟩ := cands1.exists_min_image Finset.card hcands1_ne
    obtain ⟨w₁, hw1_ne, huB1, hw1B1, hB1_ne, hw1_out, hB1_closed⟩ := (Finset.mem_filter.mp hB1_mem).2
    let R : Finset V := Finset.univ.filter fun v => v ≠ u ∧ v ≠ w₁ ∧ v ∉ B₁
    have hR_ne : R.Nonempty := by
      obtain ⟨v, hvu, hvw1, hvB1⟩ := hw1_out
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, hvw1, hvB1⟩⟩
    have hu_nR : u ∉ insert w₁ R := by
      rw [Finset.mem_insert]
      rintro (rfl | huR)
      · exact hw1_ne rfl
      · exact (Finset.mem_filter.mp huR).2.1 rfl
    have hB1_disj_R : Disjoint B₁ (insert w₁ R) := by
      rw [Finset.disjoint_left]
      intro a haB1 haR
      rw [Finset.mem_insert] at haR
      rcases haR with rfl | haR
      · exact hw1B1 haB1
      · exact (Finset.mem_filter.mp haR).2.2.2 haB1
    have hB1R_nadj : ∀ a ∈ B₁, ∀ b ∈ R, ¬ G.Adj a b := fun a ha b hb hab => by
      have hb_prop := (Finset.mem_filter.mp hb).2
      exact hb_prop.2.2 (hB1_closed a ha b hb_prop.1 hb_prop.2.1 hab)
    -- Now pick minimal inner cut `(B₂, w₂)` inside `R` (or fallback `(R, w₁)`)
    let CutInR : Finset V → V → Prop := fun B w =>
      B ⊆ R ∧ w ∈ insert w₁ R ∧ w ∉ B ∧ B.Nonempty ∧ B ⊂ R ∧
        (∀ a ∈ B, ∀ b ∈ insert w₁ R, b ≠ w → G.Adj a b → b ∈ B)
    let innerCands : Finset (Finset V) := Finset.univ.filter fun B => ∃ w, CutInR B w
    have hB2_ex : ∃ (B₂ : Finset V) (w₂ : V),
        B₂ ⊆ R ∧ w₂ ∈ insert w₁ R ∧ w₂ ∉ B₂ ∧ B₂.Nonempty ∧
        (∀ a ∈ B₂, ∀ b ∈ insert w₁ R, b ≠ w₂ → G.Adj a b → b ∈ B₂) ∧
        (∀ K ⊂ B₂, ∀ z ∈ B₂, z ∉ K → K.Nonempty →
          ∃ a ∈ K, ∃ b ∈ insert w₁ R, b ≠ z ∧ G.Adj a b ∧ b ∉ K) := by
      by_cases hIn : innerCands.Nonempty
      · obtain ⟨B₂, hB2_mem, hB2_min⟩ := innerCands.exists_min_image Finset.card hIn
        obtain ⟨w₂, hsub, hw2_mem, hw2_nB2, hB2_ne, hssub, hclosed⟩ := (Finset.mem_filter.mp hB2_mem).2
        refine ⟨B₂, w₂, hsub, hw2_mem, hw2_nB2, hB2_ne, hclosed, ?_⟩
        intro K hKB2 z hzB2 hzK hKne
        by_contra hbad
        push Not at hbad
        have hz_in : z ∈ insert w₁ R := Finset.mem_insert_of_mem (hsub hzB2)
        have hK_ssub : K ⊂ R := hKB2.trans_subset hsub
        have hK_mem : K ∈ innerCands := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, z, hK_ssub.subset, hz_in, hzK, hKne, hK_ssub, hbad⟩
        have hle := hB2_min K hK_mem
        have hlt := Finset.card_lt_card hKB2
        omega
      · refine ⟨R, w₁, Subset.rfl, Finset.mem_insert_self _ _, ?_, hR_ne, ?_, ?_⟩
        · simp [R]
        · intro a _ b hb hbw1 _
          rw [Finset.mem_insert] at hb
          exact hb.elim (fun h => (hbw1 h).elim) id
        · intro K hKR z hzR hzK hKne
          by_contra hbad
          push Not at hbad
          have hK_mem : K ∈ innerCands := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, z, hKR.subset, Finset.mem_insert_of_mem hzR, hzK, hKne, hKR, hbad⟩
          exact hIn ⟨K, hK_mem⟩
    obtain ⟨B₂, w₂, hB2_sub, hw2_mem, hw2_nB2, hB2_ne, hB2_closed, hB2_noInner⟩ := hB2_ex
    -- Both `B₁` and `B₂` contain a neighbor of `u` (by 2-connectedness of `G`)
    have hu_adj_B1 : ∃ y ∈ B₁, G.Adj u y := by
      let Sw1 : Set V := {v : V | v ≠ w₁}
      let Hw1 : SimpleGraph Sw1 := G.induce Sw1
      have hHw1_conn := h2Conn w₁
      let B1' : Finset Sw1 := Finset.univ.filter fun x => x.1 ∈ B₁
      have hB1'_ne : B1'.Nonempty := by
        obtain ⟨v, hv⟩ := hB1_ne
        exact ⟨⟨v, fun h => hw1B1 (h ▸ hv)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      have hu_mem : ⟨u, hw1_ne.symm⟩ ∉ B1' := by
        simp [B1', huB1]
      have hB1'_closed : ∀ a ∈ B1', ∀ b : Sw1, b ≠ ⟨u, hw1_ne.symm⟩ → Hw1.Adj a b → b ∈ B1' := by
        intro a ha b hbu hab
        have hba_u : b.1 ≠ u := fun h => hbu (Subtype.ext h)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hB1_closed a.1 (Finset.mem_filter.mp ha).2 b.1 hba_u b.2 hab⟩
      obtain ⟨y', hy', huy'⟩ :=
        exists_adj_in_cut_side Hw1 hHw1_conn ⟨u, hw1_ne.symm⟩ B1' hB1'_ne hu_mem hB1'_closed
      exact ⟨y'.1, (Finset.mem_filter.mp hy').2, huy'⟩
    have hw2_ne_u : w₂ ≠ u := fun h => hu_nR (h ▸ hw2_mem)
    have hu_nB2 : u ∉ B₂ := fun h => by
      have huR : u ∈ R := hB2_sub h
      exact (Finset.mem_filter.mp huR).2.1 rfl
    have hu_adj_B2 : ∃ z ∈ B₂, G.Adj u z := by
      let Sw2 : Set V := {v : V | v ≠ w₂}
      let Hw2 : SimpleGraph Sw2 := G.induce Sw2
      have hHw2_conn := h2Conn w₂
      let B2' : Finset Sw2 := Finset.univ.filter fun x => x.1 ∈ B₂
      have hB2'_ne : B2'.Nonempty := by
        obtain ⟨v, hv⟩ := hB2_ne
        exact ⟨⟨v, fun h => hw2_nB2 (h ▸ hv)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      have hu_mem : ⟨u, hw2_ne_u.symm⟩ ∉ B2' := by
        simp [B2', hu_nB2]
      have hB2'_closed : ∀ a ∈ B2', ∀ b : Sw2, b ≠ ⟨u, hw2_ne_u.symm⟩ → Hw2.Adj a b → b ∈ B2' := by
        intro a ha b hbu hab
        have hba_u : b.1 ≠ u := fun h => hbu (Subtype.ext h)
        have haB2 := (Finset.mem_filter.mp ha).2
        have hb_in : b.1 ∈ insert w₁ R := by
          by_contra hb_nin
          have hb_B1 : b.1 ∈ B₁ ∨ b.1 = u := by
            by_cases hbu1 : b.1 = u
            · exact Or.inr hbu1
            · by_cases hbw1 : b.1 = w₁
              · exact (hb_nin (hbw1 ▸ Finset.mem_insert_self _ _)).elim
              · left
                by_contra hbB1
                exact hb_nin (Finset.mem_insert_of_mem
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbu1, hbw1, hbB1⟩))
          rcases hb_B1 with hbB1 | hbu1
          · exact hB1R_nadj b.1 hbB1 a.1 (hB2_sub haB2) hab.symm
          · exact hba_u hbu1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hB2_closed a.1 haB2 b.1 hb_in b.2 hab⟩
      obtain ⟨z', hz', huz'⟩ :=
        exists_adj_in_cut_side Hw2 hHw2_conn ⟨u, hw2_ne_u.symm⟩ B2' hB2'_ne hu_mem hB2'_closed
      exact ⟨z'.1, (Finset.mem_filter.mp hz').2, huz'⟩
    obtain ⟨y, hyB1, huy⟩ := hu_adj_B1
    obtain ⟨z, hzB2, huz⟩ := hu_adj_B2
    have hyz_nadj : ¬ G.Adj y z := hB1R_nadj y hyB1 z (hB2_sub hzB2)
    have hyz_ne : y ≠ z := fun heq => by
      have hzR : z ∈ R := hB2_sub hzB2
      exact (Finset.mem_filter.mp hzR).2.2.2 (heq ▸ hyB1)
    refine ⟨u, y, z, huy, huz, hyz_nadj, hyz_ne, ?_⟩
    -- Prove `G - {y, z}` is connected by showing every vertex in `T` reaches `w₁`.
    let T : Finset V := Finset.univ.filter fun v => v ≠ y ∧ v ≠ z
    have hw1_T : w₁ ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact fun h => hw1B1 (h ▸ hyB1)
      · have hzR : z ∈ R := hB2_sub hzB2
        exact fun h => (Finset.mem_filter.mp hzR).2.2.1 h.symm
    let S1 : Finset V := insert w₁ R
    let S2 : Finset V := S1 \ B₂
    have hS2_sub_T : S2 ⊆ T := by
      intro v hv
      rw [Finset.mem_sdiff] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact fun heq => (Finset.disjoint_left.mp hB1_disj_R) (heq ▸ hyB1) hv.1
      · exact fun heq => hv.2 (heq ▸ hzB2)
    have hw2_S2 : w₂ ∈ S2 := Finset.mem_sdiff.mpr ⟨hw2_mem, hw2_nB2⟩
    have hw1_S2 : w₁ ∈ S2 := Finset.mem_sdiff.mpr
      ⟨Finset.mem_insert_self _ _, fun h => by
        have hw1R := hB2_sub h
        exact (Finset.mem_filter.mp hw1R).2.2.1 rfl⟩
    have hS2_reach_w1 : ∀ v : V, (hv : v ∈ S2) →
        (G.induce (T : Set V)).Reachable ⟨v, hS2_sub_T hv⟩ ⟨w₁, hw1_T⟩ := fun v hv => by
      let U : Finset V := Finset.univ.filter fun a => a ≠ u
      have hvS1 : v ∈ S1 := (Finset.mem_sdiff.mp hv).1
      have hS1_sub_U : S1 ⊆ U := fun a ha =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq => hu_nR (heq ▸ ha)⟩
      have hw1_S1 : w₁ ∈ S1 := Finset.mem_insert_self _ _
      have hvU : v ∈ U := hS1_sub_U hvS1
      have hw1U : w₁ ∈ U := hS1_sub_U hw1_S1
      have hU_conn := h2Conn u
      obtain ⟨p⟩ := hU_conn.preconnected ⟨v, (Finset.mem_filter.mp hvU).2⟩ ⟨w₁, (Finset.mem_filter.mp hw1U).2⟩
      let φU : G.induce ({x : V | x ≠ u} : Set V) →g G.induce (U : Set V) :=
        { toFun := fun a => ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
          map_rel' := fun h => h }
      let pU : (G.induce (U : Set V)).Walk ⟨v, hvU⟩ ⟨w₁, hw1U⟩ := p.map φU
      have hportal1 : ∀ a ∈ U, a ∉ S1 → ∀ b ∈ S1, G.Adj a b → b = w₁ := by
        intro a haU haS1 b hbS1 hab
        have haB1 : a ∈ B₁ := by
          by_contra ha_nB1
          exact haS1 (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp haU).2,
              fun heq => haS1 (heq ▸ Finset.mem_insert_self _ _), ha_nB1⟩))
        rw [Finset.mem_insert] at hbS1
        rcases hbS1 with rfl | hbR
        · rfl
        · exact (hB1R_nadj a haB1 b hbR hab).elim
      have hS1_reach : (G.induce (S1 : Set V)).Reachable ⟨v, hvS1⟩ ⟨w₁, hw1_S1⟩ :=
        reachable_induce_of_portal G S1 U w₁ hS1_sub_U hw1_S1 hportal1 pU (le_refl _) hvS1 hw1_S1
      obtain ⟨qS1⟩ := hS1_reach
      have hportal2 : ∀ a ∈ S1, a ∉ S2 → ∀ b ∈ S2, G.Adj a b → b = w₂ := by
        intro a haS1 haS2 b hbS2 hab
        have haB2 : a ∈ B₂ := by
          by_contra ha_nB2
          exact haS2 (Finset.mem_sdiff.mpr ⟨haS1, ha_nB2⟩)
        rw [Finset.mem_sdiff] at hbS2
        by_contra hbw2
        exact hbS2.2 (hB2_closed a haB2 b hbS2.1 hbw2 hab)
      have hS2_reach : (G.induce (S2 : Set V)).Reachable ⟨v, hv⟩ ⟨w₁, hw1_S2⟩ :=
        reachable_induce_of_portal G S2 S1 w₂ Finset.sdiff_subset hw2_S2 hportal2 qS1 (le_refl _) hv hw1_S2
      exact reachable_induce_mono G hS2_sub_T hv hw1_S2 hS2_reach
    have hB1_reach_w1 : ∀ v : V, (hv : v ∈ B₁.erase y) →
        (G.induce (T : Set V)).Reachable
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hv).1,
            fun heq => by
              have hzR := hB2_sub hzB2
              exact (Finset.mem_filter.mp hzR).2.2.2 (heq ▸ Finset.erase_subset _ _ hv)⟩⟩
          ⟨w₁, hw1_T⟩ := fun v hv => by
      let A1 := B₁.erase y
      let H1 := G.induce (A1 : Set V)
      let K : Finset V := A1.filter fun a =>
        ∃ ha : a ∈ A1, H1.Reachable ⟨v, hv⟩ ⟨a, ha⟩
      have hvK : v ∈ K := Finset.mem_filter.mpr ⟨hv, hv, Reachable.refl _⟩
      have hK_sub_B1 : K ⊆ A1 := Finset.filter_subset _ _
      have hK_ssub_B1 : K ⊂ B₁ := by
        rw [Finset.ssubset_iff_of_subset (hK_sub_B1.trans (Finset.erase_subset _ _))]
        exact ⟨y, hyB1, fun hyK => (Finset.mem_erase.mp (hK_sub_B1 hyK)).1 rfl⟩
      have hex_adj_w1 : ∃ a ∈ K, G.Adj a w₁ := by
        by_contra hnone
        push Not at hnone
        have huK : u ∉ K := fun hu => huB1 (Finset.erase_subset _ _ (hK_sub_B1 hu))
        have hyK : y ∉ K := fun hy => (Finset.mem_erase.mp (hK_sub_B1 hy)).1 rfl
        have hw1K : w₁ ∉ K := fun hw1 => hw1B1 (Finset.erase_subset _ _ (hK_sub_B1 hw1))
        have hK_closed : ∀ a ∈ K, ∀ b : V, b ≠ u → b ≠ y → G.Adj a b → b ∈ K := by
          intro a haK b hbu hby hab
          have haA1 := hK_sub_B1 haK
          have haB1 := Finset.erase_subset _ _ haA1
          have hbw1 : b ≠ w₁ := fun heq => hnone a haK (heq ▸ hab)
          have hbB1 : b ∈ B₁ := hB1_closed a haB1 b hbu hbw1 hab
          have hbA1 : b ∈ A1 := Finset.mem_erase.mpr ⟨hby, hbB1⟩
          obtain ⟨_, ha_reach⟩ := (Finset.mem_filter.mp haK).2
          exact Finset.mem_filter.mpr
            ⟨hbA1, hbA1, ha_reach.trans (show H1.Adj ⟨a, haA1⟩ ⟨b, hbA1⟩ from hab).reachable⟩
        have hCutK : CutSide y K :=
          ⟨huy.ne', huK, hyK, ⟨v, hvK⟩, ⟨w₁, hw1_ne, fun h => hw1B1 (h ▸ hyB1), hw1K⟩, hK_closed⟩
        have hle := hB1_min K (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hCutK⟩)
        have hlt := Finset.card_lt_card hK_ssub_B1
        omega
      obtain ⟨a, haK, haw1⟩ := hex_adj_w1
      obtain ⟨haA1, hreach_va⟩ := (Finset.mem_filter.mp haK).2
      have hA1_sub_T : A1 ⊆ T := fun x hx => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_erase.mp hx).1,
          fun heq => (Finset.mem_filter.mp (hB2_sub hzB2)).2.2.2 (heq ▸ Finset.erase_subset _ _ hx)⟩
      have hr1 := reachable_induce_mono G hA1_sub_T hv haA1 hreach_va
      have hr2 : (G.induce (T : Set V)).Adj ⟨a, hA1_sub_T haA1⟩ ⟨w₁, hw1_T⟩ := haw1
      exact hr1.trans hr2.reachable
    have hB2_reach_w1 : ∀ v : V, (hv : v ∈ B₂.erase z) →
        (G.induce (T : Set V)).Reachable
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun heq => by
              have hvR := hB2_sub (Finset.erase_subset _ _ hv)
              exact (Finset.mem_filter.mp hvR).2.2.2 (heq ▸ hyB1),
            (Finset.mem_erase.mp hv).1⟩⟩
          ⟨w₁, hw1_T⟩ := fun v hv => by
      let A2 := B₂.erase z
      let H2 := G.induce (A2 : Set V)
      let K : Finset V := A2.filter fun a =>
        ∃ ha : a ∈ A2, H2.Reachable ⟨v, hv⟩ ⟨a, ha⟩
      have hvK : v ∈ K := Finset.mem_filter.mpr ⟨hv, hv, Reachable.refl _⟩
      have hK_sub_A2 : K ⊆ A2 := Finset.filter_subset _ _
      have hK_ssub_B2 : K ⊂ B₂ := by
        rw [Finset.ssubset_iff_of_subset (hK_sub_A2.trans (Finset.erase_subset _ _))]
        exact ⟨z, hzB2, fun hzK => (Finset.mem_erase.mp (hK_sub_A2 hzK)).1 rfl⟩
      have hzK : z ∉ K := fun hz => (Finset.mem_erase.mp (hK_sub_A2 hz)).1 rfl
      obtain ⟨a, haK, b, hbS1, hbz, hab, hbK⟩ := hB2_noInner K hK_ssub_B2 z hzB2 hzK ⟨v, hvK⟩
      have hbw2 : b = w₂ := by
        by_contra hne
        have haA2 := hK_sub_A2 haK
        have haB2 := Finset.erase_subset _ _ haA2
        have hbB2 := hB2_closed a haB2 b hbS1 hne hab
        have hbA2 : b ∈ A2 := Finset.mem_erase.mpr ⟨hbz, hbB2⟩
        obtain ⟨_, ha_reach⟩ := (Finset.mem_filter.mp haK).2
        exact hbK (Finset.mem_filter.mpr
          ⟨hbA2, hbA2, ha_reach.trans (show H2.Adj ⟨a, haA2⟩ ⟨b, hbA2⟩ from hab).reachable⟩)
      rw [hbw2] at hab
      obtain ⟨haA2, hreach_va⟩ := (Finset.mem_filter.mp haK).2
      have hA2_sub_T : A2 ⊆ T := fun x hx => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,
          fun heq => (Finset.mem_filter.mp (hB2_sub (Finset.erase_subset _ _ hx))).2.2.2 (heq ▸ hyB1),
          (Finset.mem_erase.mp hx).1⟩
      have hr1 := reachable_induce_mono G hA2_sub_T hv haA2 hreach_va
      have hr2 : (G.induce (T : Set V)).Adj ⟨a, hA2_sub_T haA2⟩ ⟨w₂, hS2_sub_T hw2_S2⟩ := hab
      exact (hr1.trans hr2.reachable).trans (hS2_reach_w1 w₂ hw2_S2)
    have hnonu_reach : ∀ v : V, (hvT : v ∈ T) → v ≠ u →
        (G.induce (T : Set V)).Reachable ⟨v, hvT⟩ ⟨w₁, hw1_T⟩ := fun v hvT hvu => by
      have hvn := Finset.mem_filter.mp hvT
      by_cases hvB1 : v ∈ B₁
      · exact hB1_reach_w1 v (Finset.mem_erase.mpr ⟨hvn.2.1, hvB1⟩)
      · by_cases hvB2 : v ∈ B₂
        · exact hB2_reach_w1 v (Finset.mem_erase.mpr ⟨hvn.2.2, hvB2⟩)
        · have hvS2 : v ∈ S2 := by
            rw [Finset.mem_sdiff]
            refine ⟨?_, hvB2⟩
            by_cases hvw1 : v = w₁
            · exact hvw1 ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, hvw1, hvB1⟩)
          exact hS2_reach_w1 v hvS2
    have hAll_reach : ∀ v : {x : V | x ≠ y ∧ x ≠ z},
        (G.induce ({x : V | x ≠ y ∧ x ≠ z} : Set V)).Reachable v ⟨w₁, (Finset.mem_filter.mp hw1_T).2⟩ := by
      have hT_to_Set : ∀ {s t : V} (hs : s ∈ T) (ht : t ∈ T),
          (G.induce (T : Set V)).Reachable ⟨s, hs⟩ ⟨t, ht⟩ →
          (G.induce ({x : V | x ≠ y ∧ x ≠ z} : Set V)).Reachable
            ⟨s, (Finset.mem_filter.mp hs).2⟩ ⟨t, (Finset.mem_filter.mp ht).2⟩ := by
        intro s t hs ht ⟨q⟩
        exact ⟨q.map ({ toFun := fun a => ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
                        map_rel' := fun h => h } :
          G.induce (T : Set V) →g G.induce ({x : V | x ≠ y ∧ x ≠ z} : Set V))⟩
      rintro ⟨v, hv⟩
      have hvT : v ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      by_cases hvu : v = u
      · subst hvu
        have hdeg_u := hdeg v
        have hpos_rem : 0 < (((G.neighborFinset v).erase y).erase z).card := by
          have h1 := Finset.card_erase_le (s := G.neighborFinset v) (a := y)
          have h2 := Finset.card_erase_le (s := (G.neighborFinset v).erase y) (a := z)
          have hy_in : y ∈ G.neighborFinset v := (mem_nb (G := G)).mpr huy
          have hz_in : z ∈ (G.neighborFinset v).erase y :=
            Finset.mem_erase.mpr ⟨hyz_ne.symm, (mem_nb (G := G)).mpr huz⟩
          rw [Finset.card_erase_of_mem hz_in, Finset.card_erase_of_mem hy_in,
            SimpleGraph.card_neighborFinset_eq_degree, hdeg_u]
          omega
        obtain ⟨u', hu'⟩ := Finset.card_pos.mp hpos_rem
        have hu'z : u' ≠ z := (Finset.mem_erase.mp hu').1
        have hu'er := Finset.mem_erase.mp (Finset.mem_erase.mp hu').2
        have hu'y : u' ≠ y := hu'er.1
        have huu' : G.Adj v u' := (mem_nb (G := G)).mp hu'er.2
        have hu'T : u' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'y, hu'z⟩
        have hr1 : (G.induce ({x : V | x ≠ y ∧ x ≠ z} : Set V)).Adj
            ⟨v, hv⟩ ⟨u', hu'y, hu'z⟩ := huu'
        exact hr1.reachable.trans (hT_to_Set hu'T hw1_T (hnonu_reach u' hu'T huu'.ne'))
      · exact hT_to_Set hvT hw1_T (hnonu_reach v hvT hvu)
    exact
      { preconnected := fun a b => (hAll_reach a).trans (hAll_reach b).symm
        nonempty := ⟨⟨w₁, (Finset.mem_filter.mp hw1_T).2⟩⟩ }

end CutAndCherry

section BrooksMain

/-- **Brooks' Theorem** for a connected finite simple graph (`k ≥ 3`): if every vertex has
degree `≤ k` and the graph is not `K_{k+1}`, then it is `k`-colorable. -/
theorem brooks_colorable_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hConn : G.Connected) (hdeg : ∀ v : V, G.degree v ≤ k)
    (hNotComplete : ¬ (Fintype.card V = k + 1 ∧ ∀ a b : V, a ≠ b → G.Adj a b)) :
    G.Colorable k := by
  by_cases hreg : ∀ v : V, G.degree v = k
  · have hNotCompPair : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
      by_contra hAll
      push Not at hAll
      apply hNotComplete
      refine ⟨?_, hAll⟩
      obtain ⟨v₀⟩ := hConn.nonempty
      have huniv : Finset.univ.erase v₀ = G.neighborFinset v₀ := by
        ext w
        rw [Finset.mem_erase, mem_nb]
        exact ⟨fun ⟨hwv, _⟩ => hAll v₀ w hwv.symm, fun hadj => ⟨hadj.ne', Finset.mem_univ _⟩⟩
      have h1 := congrArg Finset.card huniv
      have hdeg_v0 := hreg v₀
      rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg_v0] at h1
      omega
    by_cases h2Conn : ∀ a : V, (G.induce ({v : V | v ≠ a} : Set V)).Connected
    · obtain ⟨x, y, z, hxy, hxz, hyz_nadj, hyz_ne, hH_conn⟩ :=
        exists_cherry_of_twoConnected G hk hConn hreg h2Conn hNotCompPair
      exact colorable_of_cherry G (by omega) hdeg x y z hxy hxz hyz_nadj hyz_ne hH_conn
    · push Not at h2Conn
      obtain ⟨a, haCut⟩ := h2Conn
      obtain ⟨x, y, hxy, _⟩ := hNotCompPair
      have hExNe : ∃ b : V, b ≠ a := if hxa : x = a then ⟨y, hxa ▸ hxy.symm⟩ else ⟨x, hxa⟩
      exact colorable_of_cutVertex G (by omega) hConn hdeg a hExNe haCut
  · push Not at hreg
    obtain ⟨r, hr⟩ := hreg
    have hr_lt : G.degree r < k := lt_of_le_of_ne (hdeg r) hr
    exact colorable_of_connected_deg_lt G (by omega) hConn hdeg r hr_lt

/-- **Brooks' Theorem for general finite simple graphs (`k ≥ 3`)**: if every vertex has
degree `≤ k` and every connected component avoids `K_{k+1}` (i.e., either has `≠ k + 1`
vertices or has two non-adjacent vertices), then `G.Colorable k`. -/
theorem brooks_colorable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hdeg : ∀ v : V, G.degree v ≤ k)
    (hNoCliqueComp : ∀ c : G.ConnectedComponent,
      let C : Finset V := Finset.univ.filter fun v => G.connectedComponentMk v = c
      ¬ (C.card = k + 1 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b)) :
    G.Colorable k := by
  have hcomp : ∀ c : G.ConnectedComponent,
      (G.induce ({v : V | G.connectedComponentMk v = c} : Set V)).Colorable k := fun c => by
    let S : Set V := {v : V | G.connectedComponentMk v = c}
    let Gc : SimpleGraph S := G.induce S
    have hGc_conn : Gc.Connected := by
      obtain ⟨v₀, hv₀⟩ := c.exists_rep
      have hreach : ∀ a : S, Gc.Reachable a ⟨v₀, hv₀⟩ := fun a => by
        obtain ⟨p⟩ := ConnectedComponent.exact (a.2.trans hv₀.symm)
        have lift : ∀ {x y : V} (q : G.Walk x y)
            (hx : G.connectedComponentMk x = c) (hy : G.connectedComponentMk y = c),
            Gc.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := fun q => by
          induction q with
          | nil => intro hx hy; have hxy : (⟨_, hx⟩ : S) = ⟨_, hy⟩ := rfl; rw [hxy]
          | @cons s t _ hst _ ihq =>
            intro hs ht
            have htc : G.connectedComponentMk t = c :=
              (ConnectedComponent.connectedComponentMk_eq_of_adj hst).symm.trans hs
            exact (show Gc.Adj ⟨s, hs⟩ ⟨t, htc⟩ from hst).reachable.trans (ihq htc ht)
        exact lift p a.2 hv₀
      exact
        { preconnected := fun a b => (hreach a).trans (hreach b).symm
          nonempty := ⟨⟨v₀, hv₀⟩⟩ }
    have hGc_deg : ∀ v : S, Gc.degree v ≤ k := fun v => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      calc (Gc.neighborFinset v).card
          ≤ (G.neighborFinset v.1).card :=
            Finset.card_le_card_of_injOn Subtype.val
              (fun w hw => (mem_nb (G := G)).mpr (show G.Adj v.1 w.1 from (mem_nb (G := Gc)).mp hw))
              (fun _ _ _ _ h => Subtype.ext h)
        _ ≤ k := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v.1
    have hGc_notK : ¬ (Fintype.card S = k + 1 ∧ ∀ a b : S, a ≠ b → Gc.Adj a b) := by
      rintro ⟨hcard, hadj⟩
      apply hNoCliqueComp c
      let C : Finset V := Finset.univ.filter fun v => G.connectedComponentMk v = c
      have hC_card : C.card = Fintype.card S := by
        let e : C ≃ S :=
          { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
            invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Fintype.card_coe C, Fintype.card_congr e]
      refine ⟨hC_card.trans hcard, fun a ha b hb hab => ?_⟩
      exact hadj ⟨a, (Finset.mem_filter.mp ha).2⟩ ⟨b, (Finset.mem_filter.mp hb).2⟩
        (fun h => hab (congrArg Subtype.val h))
    exact brooks_colorable_of_connected Gc hk hGc_conn hGc_deg hGc_notK
  let col_c : ∀ c : G.ConnectedComponent,
      (G.induce ({v : V | G.connectedComponentMk v = c} : Set V)).Coloring (Fin k) :=
    fun c => Classical.choice (hcomp c)
  have hcol_congr : ∀ {c₁ c₂ : G.ConnectedComponent} (h : c₁ = c₂) (x : V)
      (hx1 : G.connectedComponentMk x = c₁) (hx2 : G.connectedComponentMk x = c₂),
      col_c c₁ ⟨x, hx1⟩ = col_c c₂ ⟨x, hx2⟩ := by
    intro c₁ c₂ h x hx1 hx2; subst h; rfl
  exact ⟨Coloring.mk (fun v => col_c (G.connectedComponentMk v) ⟨v, rfl⟩) fun {u v} huv => by
    have hc_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.connectedComponentMk_eq_of_adj huv
    let Sv : Set V := {x | G.connectedComponentMk x = G.connectedComponentMk v}
    let col_v := col_c (G.connectedComponentMk v)
    have h1 := col_v.valid (show (G.induce Sv).Adj ⟨u, hc_eq⟩ ⟨v, rfl⟩ from huv)
    rw [← hcol_congr hc_eq u rfl hc_eq] at h1
    exact h1⟩

/-- **Independence Lower Bound via Brooks' Theorem**: If `G` has maximum degree `≤ k` (`k ≥ 3`)
and no connected component isomorphic to `K_{k+1}`, then `G` has an independent set `S` with
`|V| ≤ k * |S|`. -/
theorem exists_indepSet_mul_ge_card_of_brooks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k)
    (hdeg : ∀ v : V, G.degree v ≤ k)
    (hNoCliqueComp : ∀ c : G.ConnectedComponent,
      let C : Finset V := Finset.univ.filter fun v => G.connectedComponentMk v = c
      ¬ (C.card = k + 1 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → G.Adj a b)) :
    ∃ S : Finset V, G.IsIndepSet (S : Set V) ∧ Fintype.card V ≤ k * S.card := by
  obtain ⟨col⟩ := brooks_colorable G hk hdeg hNoCliqueComp
  let classOf : Fin k → Finset V := fun c => Finset.univ.filter fun v => col v = c
  have hU_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨cmax, _, hcmax⟩ :=
    (Finset.univ : Finset (Fin k)).exists_max_image (fun c => (classOf c).card) hU_ne
  have hbi_le : ∀ s : Finset (Fin k),
      (s.biUnion classOf).card ≤ s.card * (classOf cmax).card := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert c s hc ih =>
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hc]
      calc (classOf c ∪ s.biUnion classOf).card
          ≤ (classOf c).card + (s.biUnion classOf).card := Finset.card_union_le _ _
        _ ≤ (classOf cmax).card + s.card * (classOf cmax).card :=
            Nat.add_le_add (hcmax c (Finset.mem_univ _)) ih
        _ = (s.card + 1) * (classOf cmax).card := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have huniv : (Finset.univ : Finset (Fin k)).biUnion classOf = Finset.univ := by
    ext v; simp [classOf]
  have hcard_le : Fintype.card V ≤ k * (classOf cmax).card := by
    have h1 := hbi_le Finset.univ
    rw [huniv, Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  refine ⟨classOf cmax, ?_, hcard_le⟩
  rw [G.isIndepSet_iff]
  intro u hu v hv _ hadj
  exact col.valid hadj ((Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2.trans
    (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2.symm)

end BrooksMain

end IndepDomination
