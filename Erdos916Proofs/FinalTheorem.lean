/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos916Proofs.MainTheorem

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Thomassen's Theorem (Erdős Problem #916): Subcase B and Final Strong Induction

Completes the unconditional proof of `Erdos916.erdos_916` (Thomassen 1974, *Arch. Math.* 25,
210–215) in stock Mathlib with `0` `sorry`, `0` custom axioms, and `0` `native_decide`:
- `subcase_not_good`: dispatches `wm_decomp_of_not_good` to Types I, II, III.
- `not_subset_four_of_pair_edges`: rules out `goodSet F ⊆ {p, q, u, w}` for the tight `s_pq = 0`
  2-cut piece in `P1_indep`.
- `five_good_of_adj_deg3`: closes `P1_indep` when two degree-3 vertices are adjacent.
- `thomassen_ind : ∀ n : ℕ, IndHypFull n`.
- `erdos_916_proof`: matches `Challenge.lean` (`Erdos916.erdos_916`) token-for-token.
-/

@[expose] public section

open SimpleGraph

namespace Erdos916Proofs

/-! ### Small Helpers for Cuts, Lifting, and Base Cases -/

/-- Dispatches Subcase A (`¬ IsGoodVertex G z`) across Types I, II, and III. -/
lemma subcase_not_good {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n)
    (he : G.edgeFinset.card = 2 * Fintype.card V - 2 ∨ G.edgeFinset.card = 2 * Fintype.card V - 1)
    {z : V} (hz_deg : G.degree z = 3) (hnot : ¬ IsGoodVertex G z) :
    5 ≤ (goodSet G).card := by
  obtain ⟨a₁, a₂, a₃, h12, h13, h23, hz1, hz2, hz3, hz_n⟩ := three_neighbors_of_degree_eq_three hz_deg
  obtain ⟨W⟩ := wm_decomp_of_not_good h3 hz_n h12 h13 h23 hz1 hz2 hz3 hnot
  rcases W.hB₁_shape with ⟨hB1, _⟩ | ⟨h21, _⟩ <;>
  rcases W.hB₂_shape with ⟨hB2, _⟩ | ⟨h22, _⟩
  · exact subcase_type1 ih h3 hlt he hz_n h12 h13 h23 W hB1 hB2
  · exact subcase_type2 ih h3 hlt he hz_n h12 h13 h23 W.swap h22.1 hB1
  · exact subcase_type2 ih h3 hlt he hz_n h12 h13 h23 W h21.1 hB2
  · exact subcase_type3 ih h3 hlt he hz_n h12 h13 h23 W h21.1 h22.1

/-- Edge count and cardinality split across a 2-cut `{p, q}` separating `A` and `B`. -/
lemma split_2cut {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj]
    {p q : V} {A B : Finset V} (hpq : p ≠ q) (hAB : Disjoint A B)
    (hun : A ∪ B = (Finset.univ.erase p).erase q)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ F.Adj a b) :
    let X := A ∪ {p, q}
    let Y := B ∪ {p, q}
    X ∪ Y = Finset.univ ∧ X ∩ Y = {p, q} ∧
    X.card + Y.card = Fintype.card V + 2 ∧
    (edgesIn F X).card + (edgesIn F Y).card = F.edgeFinset.card + (if F.Adj p q then 1 else 0) := by
  intro X Y
  have hXY_un : X ∪ Y = Finset.univ := by
    ext w; simp only [X, Y, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_cases h1 : w = p; · exact Or.inl (Or.inr (Or.inl h1))
    by_cases h2 : w = q; · exact Or.inl (Or.inr (Or.inr h2))
    rcases Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ w⟩⟩) with hA | hB
    · exact Or.inl (Or.inl hA)
    · exact Or.inr (Or.inl hB)
  have hXY_int : X ∩ Y = {p, q} := by
    ext w; simp only [X, Y, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (Finset.disjoint_left.1 hAB h1 h2).elim
      · exact h2
      · exact h1
      · exact h1, fun h => ⟨Or.inr h, Or.inr h⟩⟩
  have hsc : X.card + Y.card = Fintype.card V + 2 := by
    have := Finset.card_union_add_card_inter X Y
    rw [hXY_un, Finset.card_univ, hXY_int, Finset.card_pair hpq] at this; omega
  have hcov : ∀ x y, F.Adj x y → (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) := fun x y hxy => by
    by_cases h1 : x = p
    · by_cases hy : y ∈ X
      · exact Or.inl ⟨Finset.mem_union_right _ (by simp [h1]), hy⟩
      · exact Or.inr ⟨Finset.mem_union_right _ (by simp [h1]),
          (Finset.mem_union.1 (hXY_un ▸ Finset.mem_univ y)).resolve_left hy⟩
    by_cases h2 : x = q
    · by_cases hy : y ∈ X
      · exact Or.inl ⟨Finset.mem_union_right _ (by simp [h2]), hy⟩
      · exact Or.inr ⟨Finset.mem_union_right _ (by simp [h2]),
          (Finset.mem_union.1 (hXY_un ▸ Finset.mem_univ y)).resolve_left hy⟩
    rcases Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ x⟩⟩) with hxA | hxB
    · refine Or.inl ⟨Finset.mem_union_left _ hxA, ?_⟩
      by_cases hy1 : y = p; · exact Finset.mem_union_right _ (by simp [hy1])
      by_cases hy2 : y = q; · exact Finset.mem_union_right _ (by simp [hy2])
      exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hy2, Finset.mem_erase.2 ⟨hy1, Finset.mem_univ y⟩⟩)).resolve_right
        fun hyB => hno x hxA y hyB hxy)
    · refine Or.inr ⟨Finset.mem_union_left _ hxB, ?_⟩
      by_cases hy1 : y = p; · exact Finset.mem_union_right _ (by simp [hy1])
      by_cases hy2 : y = q; · exact Finset.mem_union_right _ (by simp [hy2])
      exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hy2, Finset.mem_erase.2 ⟨hy1, Finset.mem_univ y⟩⟩)).resolve_left
        fun hyA => hno y hyA x hxB hxy.symm)
  have hse := card_edgesIn_union_eq F X Y hcov
  rw [hXY_un, edgesIn_univ, hXY_int, card_edgesIn_pair F hpq] at hse
  exact ⟨hXY_un, hXY_int, hsc, hse.symm⟩

/-- Lift `goodSet (addEdge (F.induce (S : Set V)) x y) \ {x, y}` to `goodSet F ∩ (S \ {x, y})`
whenever a path `r : x → y` in `F` avoids `S` internally. -/
lemma good_addEdge_diff_subset {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {S : Finset V} {x y : V}
    (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y)
    (r : F.Walk x y) (hr : r.IsPath) (hr_int : ∀ t ∈ r.support, t ∈ S → t = x ∨ t = y) :
    ∀ v : S, v ∈ goodSet (addEdge (F.induce (S : Set V)) ⟨x, hxS⟩ ⟨y, hyS⟩) →
      v.val ≠ x → v.val ≠ y → v.val ∈ goodSet F := by
  intro v hv hvx hvy
  let x0 : S := ⟨x, hxS⟩; let y0 : S := ⟨y, hyS⟩
  let H : SimpleGraph (S : Set V) := addEdge (F.induce (S : Set V)) x0 y0
  let f : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : ∀ a b : S, H.Adj a b → s(a, b) ≠ s(x0, y0) → F.Adj (f a) (f b) := by
    intro a b hab hne; rw [addEdge_adj] at hab
    rcases hab with h | ⟨h, _⟩
    · exact h
    · exfalso; apply hne; rw [Sym2.eq_iff]; exact h
  exact (mem_goodSet F _).2 (isGoodVertex_replace_edge f hsub (fun h => hxy (congrArg Subtype.val h))
    ((mem_goodSet H v).1 hv) (fun h => hvx (congrArg Subtype.val h)) (fun h => hvy (congrArg Subtype.val h))
    r hr fun t ht a hta => by
      rcases hr_int t ht (hta ▸ a.property) with h1 | h2
      · exact Or.inl (Subtype.ext (hta.symm.trans h1))
      · exact Or.inr (Subtype.ext (hta.symm.trans h2)))

/-- Cardinality version of `good_addEdge_diff_subset`. -/
lemma card_good_addEdge_diff_le {V : Type*} [Fintype V] [DecidableEq V]
    {F : SimpleGraph V} [DecidableRel F.Adj] {S : Finset V} {x y : V}
    (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y)
    (r : F.Walk x y) (hr : r.IsPath) (hr_int : ∀ t ∈ r.support, t ∈ S → t = x ∨ t = y) :
    ((goodSet (addEdge (F.induce (S : Set V)) ⟨x, hxS⟩ ⟨y, hyS⟩)).card - 2) ≤
      (goodSet F ∩ (S \ {x, y})).card := by
  classical
  let x0 : S := ⟨x, hxS⟩; let y0 : S := ⟨y, hyS⟩
  let H : SimpleGraph (S : Set V) := addEdge (F.induce (S : Set V)) x0 y0
  let f : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hcard_sd : (goodSet H).card - 2 ≤ (goodSet H \ ({x0, y0} : Finset S)).card := by
    have h1 := Finset.card_sdiff_add_card_inter (goodSet H) ({x0, y0} : Finset S)
    have h2 : (goodSet H ∩ {x0, y0}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    omega
  have hsubG : (goodSet H \ ({x0, y0} : Finset S)).image f ⊆ goodSet F ∩ (S \ {x, y}) := by
    intro w hw; rcases Finset.mem_image.1 hw with ⟨v, hv, rfl⟩
    rcases Finset.mem_sdiff.1 hv with ⟨hvG, hvn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvn
    exact Finset.mem_inter.2
      ⟨good_addEdge_diff_subset hxS hyS hxy r hr hr_int v hvG
          (fun h => hvn.1 (Subtype.ext h)) (fun h => hvn.2 (Subtype.ext h)),
       Finset.mem_sdiff.2 ⟨v.property, by
         simp only [f, Finset.mem_insert, Finset.mem_singleton, not_or]
         exact ⟨fun h => hvn.1 (Subtype.ext h), fun h => hvn.2 (Subtype.ext h)⟩⟩⟩
  calc (goodSet H).card - 2 ≤ (goodSet H \ ({x0, y0} : Finset S)).card := hcard_sd
    _ = ((goodSet H \ ({x0, y0} : Finset S)).image f).card := (Finset.card_image_of_injective _ f.injective).symm
    _ ≤ (goodSet F ∩ (S \ {x, y})).card := Finset.card_le_card hsubG

/-- Every graph on 5 vertices with at least 9 edges has all 5 vertices good (`K₅ - e` or `K₅`). -/
lemma five_good_of_card_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 5)
    (he : 9 ≤ G.edgeFinset.card) :
    5 ≤ (goodSet G).card := by
  have htop_card : (⊤ : SimpleGraph V).edgeFinset.card = 10 := by
    have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = 4 := fun v => by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
        ext x; simp [ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    have hsum : ∑ v : V, (⊤ : SimpleGraph V).degree v = 20 := by simp [hdeg, hcard]
    have := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
    omega
  have huniq_miss : ∀ {x₁ y₁ x₂ y₂ : V}, x₁ ≠ y₁ → x₂ ≠ y₂ → ¬ G.Adj x₁ y₁ → ¬ G.Adj x₂ y₂ →
      s(x₁, y₁) = s(x₂, y₂) := by
    intro x₁ y₁ x₂ y₂ h1 h2 hn1 hn2; by_contra hne
    have hsub : G.edgeFinset ⊆ ((⊤ : SimpleGraph V).edgeFinset.erase s(x₁, y₁)).erase s(x₂, y₂) :=
      fun e he' => Finset.mem_erase.2 ⟨fun hm => hn2 (by simpa [hm] using (SimpleGraph.mem_edgeFinset.1 he')),
        Finset.mem_erase.2 ⟨fun hm => hn1 (by simpa [hm] using (SimpleGraph.mem_edgeFinset.1 he')),
          SimpleGraph.mem_edgeFinset.2 (by simpa using G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 he'))⟩⟩
    have hm1 : s(x₁, y₁) ∈ (⊤ : SimpleGraph V).edgeFinset := SimpleGraph.mem_edgeFinset.2 (by simpa using h1)
    have hm2 : s(x₂, y₂) ∈ (⊤ : SimpleGraph V).edgeFinset.erase s(x₁, y₁) :=
      Finset.mem_erase.2 ⟨Ne.symm hne, SimpleGraph.mem_edgeFinset.2 (by simpa using h2)⟩
    have := (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1, htop_card])
    omega
  have hadj : ∀ {p q r s : V}, p ≠ q → r ≠ s → ¬ G.Adj p q → s(p, q) ≠ s(r, s) → G.Adj r s :=
    fun hpq hrs hnp hne => by_contra fun hnr => hne (huniq_miss hpq hrs hnp hnr)
  have hne_s : ∀ {p q r s : V}, (p ≠ r ∨ q ≠ s) → (p ≠ s ∨ q ≠ r) → s(p, q) ≠ s(r, s) := by
    rintro p q r s h1 h2 hEq
    rcases Sym2.eq_iff.1 hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1.elim (fun h => h rfl) (fun h => h rfl)
    · exact h2.elim (fun h => h rfl) (fun h => h rfl)
  have hall_good : goodSet G = Finset.univ := by
    ext v; simp only [mem_goodSet, Finset.mem_univ, iff_true]
    have hrem : (Finset.univ.erase v).card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    rcases Finset.card_eq_four.1 hrem with ⟨x, y, z, w, hxy, hxz, hxw, hyz, hyw, hzw, hEq⟩
    have hvx : v ≠ x := (Finset.mem_erase.1 (hEq.symm ▸ Finset.mem_insert_self x _)).1.symm
    have hvy : v ≠ y := (Finset.mem_erase.1 (hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y _))).1.symm
    have hvz : v ≠ z := (Finset.mem_erase.1 (hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self z _)))).1.symm
    have hvw : v ≠ w := (Finset.mem_erase.1 (hEq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))))).1.symm
    by_cases hn_vx : ¬ G.Adj v x
    · exact isGoodVertex_of_triangle
        (hadj hvx hvy hn_vx (hne_s (Or.inr hxy) (Or.inl hvy)))
        (hadj hvx hvz hn_vx (hne_s (Or.inr hxz) (Or.inl hvz)))
        (hadj hvx hvw hn_vx (hne_s (Or.inr hxw) (Or.inl hvw)))
        (hadj hvx hyz hn_vx (hne_s (Or.inl hvy) (Or.inl hvz)))
        (hadj hvx hzw hn_vx (hne_s (Or.inl hvz) (Or.inl hvw)))
        (hadj hvx hyw.symm hn_vx (hne_s (Or.inl hvw) (Or.inl hvy)))
    by_cases hn_vy : ¬ G.Adj v y
    · exact isGoodVertex_of_triangle (by_contra hn_vx)
        (hadj hvy hvz hn_vy (hne_s (Or.inr hyz) (Or.inl hvz)))
        (hadj hvy hvw hn_vy (hne_s (Or.inr hyw) (Or.inl hvw)))
        (hadj hvy hxz hn_vy (hne_s (Or.inl hvx) (Or.inl hvz)))
        (hadj hvy hzw hn_vy (hne_s (Or.inl hvz) (Or.inl hvw)))
        (hadj hvy hxw.symm hn_vy (hne_s (Or.inl hvw) (Or.inl hvx)))
    by_cases hn_vz : ¬ G.Adj v z
    · exact isGoodVertex_of_triangle (by_contra hn_vx) (by_contra hn_vy)
        (hadj hvz hvw hn_vz (hne_s (Or.inr hzw) (Or.inl hvw)))
        (hadj hvz hxy hn_vz (hne_s (Or.inl hvx) (Or.inl hvy)))
        (hadj hvz hyw hn_vz (hne_s (Or.inl hvy) (Or.inl hvw)))
        (hadj hvz hxw.symm hn_vz (hne_s (Or.inl hvw) (Or.inl hvx)))
    by_cases hn_vw : ¬ G.Adj v w
    · exact isGoodVertex_of_triangle (by_contra hn_vx) (by_contra hn_vy) (by_contra hn_vz)
        (hadj hvw hxy hn_vw (hne_s (Or.inl hvx) (Or.inl hvy)))
        (hadj hvw hyz hn_vw (hne_s (Or.inl hvy) (Or.inl hvz)))
        (hadj hvw hxz.symm hn_vw (hne_s (Or.inl hvz) (Or.inl hvx)))
    push Not at hn_vx hn_vy hn_vz hn_vw
    by_cases h1 : ¬ G.Adj x y
    · exact isGoodVertex_of_triangle hn_vx hn_vz hn_vw
        (hadj hxy hxz h1 (hne_s (Or.inr hyz) (Or.inl hxz)))
        (hadj hxy hzw h1 (hne_s (Or.inl hxz) (Or.inl hxw)))
        (hadj hxy hxw.symm h1 (hne_s (Or.inl hxw) (Or.inr hyw)))
    by_cases h2 : ¬ G.Adj x z
    · exact isGoodVertex_of_triangle hn_vx hn_vy hn_vw (by_contra h1)
        (hadj hxz hyw h2 (hne_s (Or.inl hxy) (Or.inl hxw)))
        (hadj hxz hxw.symm h2 (hne_s (Or.inl hxw) (Or.inr hzw)))
    by_cases h3 : ¬ G.Adj y z
    · exact isGoodVertex_of_triangle hn_vx hn_vy hn_vw (by_contra h1)
        (hadj hyz hyw h3 (hne_s (Or.inr hzw) (Or.inl hyw)))
        (hadj hyz hxw.symm h3 (hne_s (Or.inl hyw) (Or.inl hxy.symm)))
    push Not at h1 h2 h3
    exact isGoodVertex_of_triangle hn_vx hn_vy hn_vz h1 h3 h2.symm
  rw [hall_good, Finset.card_univ, hcard]

/-- In a graph on `n ≥ 5` with `δ ≥ 3`, a 0-cut or 1-cut yields `5 ≤ |goodSet F|` when `e = 2n - 2`
and `ih.1.1, ih.2` hold below `n`. -/
lemma isTwoConnected_of_no_five_good {n : ℕ} (ih : IndHypFull n)
    {W : Type} [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hlt : Fintype.card W < n) (hn5 : 5 ≤ Fintype.card W)
    (he : F.edgeFinset.card = 2 * Fintype.card W - 2)
    (hdeg3 : ∀ x : W, 3 ≤ F.degree x) (hno5 : (goodSet F).card < 5) :
    IsTwoConnected F := by
  have h0cut : ∀ (C D : Finset W), C.Nonempty → D.Nonempty → Disjoint C D →
      C ∪ D = Finset.univ → (∀ a ∈ C, ∀ b ∈ D, ¬ F.Adj a b) → False := by
    intro C D ⟨c0, hc0⟩ ⟨d0, hd0⟩ hCD hun hno
    have hcov : ∀ x y, F.Adj x y → (x ∈ C ∧ y ∈ C) ∨ (x ∈ D ∧ y ∈ D) := fun x y hxy => by
      rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ x) with hx1 | hx2 <;>
      rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ y) with hy1 | hy2
      · exact Or.inl ⟨hx1, hy1⟩
      · exact (hno x hx1 y hy2 hxy).elim
      · exact (hno y hy1 x hx2 hxy.symm).elim
      · exact Or.inr ⟨hx2, hy2⟩
    have hse := card_edgesIn_union_eq F C D hcov
    rw [hun, edgesIn_univ, Finset.disjoint_iff_inter_eq_empty.1 hCD, card_edgesIn_empty] at hse
    have hsc : C.card + D.card = Fintype.card W := by
      have := Finset.card_union_of_disjoint hCD; rw [hun, Finset.card_univ] at this; exact this.symm
    have hC4 : 4 ≤ C.card := card_add_three_le_of_deg_ge hc0 (hdeg3 c0) fun y hy =>
      (Finset.mem_union.1 (hun ▸ Finset.mem_univ y)).resolve_right fun hD => hno c0 hc0 y hD hy
    have hD4 : 4 ≤ D.card := card_add_three_le_of_deg_ge hd0 (hdeg3 d0) fun y hy =>
      (Finset.mem_union.1 (hun ▸ Finset.mem_univ y)).resolve_left fun hC => hno y hC d0 hd0 hy.symm
    by_cases hCd : 2 * C.card - 1 ≤ (edgesIn F C).card
    · exact absurd (dense5_of_set ih (by omega) (by omega) hCd) (by omega)
    by_cases hDd : 2 * D.card - 1 ≤ (edgesIn F D).card
    · exact absurd (dense5_of_set ih (by omega) (by omega) hDd) (by omega)
    have h4C := four_good_of_set (G := F) (S := C) ih (by omega) hC4 (by omega)
    have h4D := four_good_of_set (G := F) (S := D) ih (by omega) hD4 (by omega)
    have hd : Disjoint (goodSet F ∩ C) (goodSet F ∩ D) :=
      Finset.disjoint_left.2 fun x h1 h2 => Finset.disjoint_left.1 hCD (Finset.mem_inter.1 h1).2 (Finset.mem_inter.1 h2).2
    have hleG : ((goodSet F ∩ C) ∪ (goodSet F ∩ D)).card ≤ (goodSet F).card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    rw [Finset.card_union_of_disjoint hd] at hleG; omega
  refine ⟨by omega, fun v => ?_⟩
  by_contra hnotc
  have hne_v : (Finset.univ.erase v).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega)
  obtain ⟨C, D, ⟨c0, hc0⟩, ⟨d0, hd0⟩, hCD, hun_v, hno_v⟩ :=
    partition_of_not_isConnectedSet F (Finset.univ.erase v) hne_v
      (by rw [show ((Finset.univ.erase v : Finset W) : Set W) = {v}ᶜ by ext w; simp]; exact hnotc)
  let X : Finset W := insert v C; let Y : Finset W := insert v D
  have hXY_un : X ∪ Y = Finset.univ := by
    ext y; simp only [X, Y, Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
    by_cases hyv : y = v; · exact Or.inl (Or.inl hyv)
    rcases Finset.mem_union.1 (hun_v ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩) with hC | hD
    · exact Or.inl (Or.inr hC)
    · exact Or.inr (Or.inr hD)
  have hXY_int : X ∩ Y = {v} := by
    ext y; simp only [X, Y, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => by
      rcases h1 with rfl | hC
      · rfl
      rcases h2 with rfl | hD
      · rfl
      exact (Finset.disjoint_left.1 hCD hC hD).elim,
      fun hy => ⟨Or.inl hy, Or.inl hy⟩⟩
  have hsc : X.card + Y.card = Fintype.card W + 1 := by
    have := Finset.card_union_add_card_inter X Y; rw [hXY_un, Finset.card_univ, hXY_int, Finset.card_singleton] at this; omega
  have hcov : ∀ a b, F.Adj a b → (a ∈ X ∧ b ∈ X) ∨ (a ∈ Y ∧ b ∈ Y) := fun a b hab => by
    by_cases hav : a = v
    · by_cases hbv : b = v
      · exact Or.inl ⟨Finset.mem_insert.2 (Or.inl hav), Finset.mem_insert.2 (Or.inl hbv)⟩
      · rcases Finset.mem_union.1 (hun_v ▸ Finset.mem_erase.2 ⟨hbv, Finset.mem_univ b⟩) with hC | hD
        · exact Or.inl ⟨Finset.mem_insert.2 (Or.inl hav), Finset.mem_insert_of_mem hC⟩
        · exact Or.inr ⟨Finset.mem_insert.2 (Or.inl hav), Finset.mem_insert_of_mem hD⟩
    · rcases Finset.mem_union.1 (hun_v ▸ Finset.mem_erase.2 ⟨hav, Finset.mem_univ a⟩) with hC | hD
      · refine Or.inl ⟨Finset.mem_insert_of_mem hC, ?_⟩
        by_cases hbv : b = v; · exact Finset.mem_insert.2 (Or.inl hbv)
        exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun_v ▸ Finset.mem_erase.2 ⟨hbv, Finset.mem_univ b⟩)).resolve_right fun hD => hno_v a hC b hD hab)
      · refine Or.inr ⟨Finset.mem_insert_of_mem hD, ?_⟩
        by_cases hbv : b = v; · exact Finset.mem_insert.2 (Or.inl hbv)
        exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun_v ▸ Finset.mem_erase.2 ⟨hbv, Finset.mem_univ b⟩)).resolve_left fun hC => hno_v b hC a hD hab.symm)
  have hse := card_edgesIn_union_eq F X Y hcov
  rw [hXY_un, edgesIn_univ, hXY_int, card_edgesIn_singleton] at hse
  have hX4 : 4 ≤ X.card := card_add_three_le_of_deg_ge (Finset.mem_insert_of_mem hc0) (hdeg3 c0) fun y hy => by
    by_cases hyv : y = v; · exact Finset.mem_insert.2 (Or.inl hyv)
    exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun_v ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩)).resolve_right fun hD => hno_v c0 hc0 y hD hy)
  have hY4 : 4 ≤ Y.card := card_add_three_le_of_deg_ge (Finset.mem_insert_of_mem hd0) (hdeg3 d0) fun y hy => by
    by_cases hyv : y = v; · exact Finset.mem_insert.2 (Or.inl hyv)
    exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun_v ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩)).resolve_left fun hC => hno_v y hC d0 hd0 hy.symm)
  by_cases hXd : 2 * X.card - 1 ≤ (edgesIn F X).card
  · exact absurd (dense5_of_set ih (by omega) (by omega) hXd) (by omega)
  by_cases hYd : 2 * Y.card - 1 ≤ (edgesIn F Y).card
  · exact absurd (dense5_of_set ih (by omega) (by omega) hYd) (by omega)
  have h4X := four_good_of_set (G := F) (S := X) ih (by omega) hX4 (by omega)
  have h4Y := four_good_of_set (G := F) (S := Y) ih (by omega) hY4 (by omega)
  have hi : ((goodSet F ∩ X) ∩ (goodSet F ∩ Y)).card ≤ 1 := by
    have : (goodSet F ∩ X) ∩ (goodSet F ∩ Y) ⊆ {v} := fun y hy =>
      hXY_int ▸ Finset.mem_inter.2 ⟨(Finset.mem_inter.1 (Finset.mem_inter.1 hy).1).2, (Finset.mem_inter.1 (Finset.mem_inter.1 hy).2).2⟩
    exact (Finset.card_le_card this).trans (by simp)
  have hu := Finset.card_union_add_card_inter (goodSet F ∩ X) (goodSet F ∩ Y)
  have hleG : ((goodSet F ∩ X) ∪ (goodSet F ∩ Y)).card ≤ (goodSet F).card :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  omega

set_option maxHeartbeats 600000 in
/-- No graph `F` on `m ≥ 5` vertices with `e(F) = 2m - 2`, disjoint edges `pq, uw`, `deg u = 3`,
`deg w ≥ 4`, `deg ≥ 3` outside `{p, q}`, and no 2-cut separating a nonempty subset disjoint from
`{p, q, u, w}` can satisfy `goodSet F ⊆ {p, q, u, w}`. -/
lemma not_subset_four_of_pair_edges {n : ℕ} (ih : IndHypFull n) :
    ∀ m : ℕ, m < n →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj],
      Fintype.card W = m → 5 ≤ m → F.edgeFinset.card = 2 * m - 2 →
      ∀ (p q u w : W),
        p ≠ q → p ≠ u → p ≠ w → q ≠ u → q ≠ w → u ≠ w →
        F.Adj p q → F.Adj u w →
        (∀ x : W, x ≠ p → x ≠ q → 3 ≤ F.degree x) →
        F.degree u = 3 → 4 ≤ F.degree w →
        (∀ (x y : W) (C D : Finset W), x ≠ y → C.Nonempty → D.Nonempty → Disjoint C D →
          x ∉ C → y ∉ C → x ∉ D → y ∉ D →
          C ∪ D = (Finset.univ.erase x).erase y →
          (∀ a ∈ C, ∀ b ∈ D, ¬ F.Adj a b) →
          (C ∩ ({p, q, u, w} : Finset W)).Nonempty ∧ (D ∩ ({p, q, u, w} : Finset W)).Nonempty) →
        ∃ v ∈ goodSet F, v ∉ ({p, q, u, w} : Finset W) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m im =>
  intro hmn W _ _ F _ hcard hm5 he p q u w hpq hpu hpw hqu hqw huw he_pq he_uw hdeg_ge hdu hdw hno2c
  classical
  by_contra hnone; push Not at hnone
  have hsub4 : goodSet F ⊆ ({p, q, u, w} : Finset W) := fun v hv => hnone v hv
  have hc4 : ({p, q, u, w} : Finset W).card = 4 := by simp [hpq, hpu, hpw, hqu, hqw, huw]
  have hle4 : (goodSet F).card ≤ 4 := (Finset.card_le_card hsub4).trans hc4.le
  have hge4 : 4 ≤ (goodSet F).card := ih.1.1 W F (by omega) (by omega) (by omega)
  -- `F` cannot be 3-connected by `P1_indep`, because `pq` and `uw` are edges.
  by_cases h3F : IsThreeConnected F
  · rcases ih.1.2.1 W F (by omega) h3F (by omega) (by omega) with h5 | hind
    · omega
    · have hnpq : (goodSet F ∩ {p, q}).card ≤ 1 := by
        by_contra hgt
        have heq : goodSet F ∩ {p, q} = {p, q} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair hpq]; omega)
        exact hind p (Finset.mem_inter.1 (heq.symm ▸ Finset.mem_insert_self p _)).1 q (Finset.mem_inter.1 (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q))).1 he_pq
      have hnuw : (goodSet F ∩ {u, w}).card ≤ 1 := by
        by_contra hgt
        have heq : goodSet F ∩ {u, w} = {u, w} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair huw]; omega)
        exact hind u (Finset.mem_inter.1 (heq.symm ▸ Finset.mem_insert_self u _)).1 w (Finset.mem_inter.1 (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))).1 he_uw
      have hcov : goodSet F ⊆ (goodSet F ∩ {p, q}) ∪ (goodSet F ∩ {u, w}) := fun v hv => by
        have := hsub4 hv; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl <;> simp [hv]
      have := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _); omega
  -- If `∃ z, F.degree z ≤ 2`, delete `z` to get 4 good vertices in `univ.erase z`, contradiction.
  by_cases hdeg2 : ∃ z : W, F.degree z ≤ 2
  · rcases hdeg2 with ⟨z, hz⟩
    have hz_pq : z = p ∨ z = q := by by_contra hno; push Not at hno; have := hdeg_ge z hno.1 hno.2; omega
    let S : Finset W := Finset.univ.erase z
    have hSc : S.card = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, hcard]
    have hS_ft : Fintype.card (S : Set W) = S.card := finset_card_coe_set S
    have hSe : (F.induce (S : Set W)).edgeFinset.card + F.degree z = F.edgeFinset.card := card_edgesIn_univ_erase_eq F z
    have h4 := (ih.1.1 (S : Set W) (F.induce (S : Set W)) (by rw [hS_ft]; omega) (by rw [hS_ft]; omega) (by rw [hS_ft]; omega)).trans
      card_goodSet_induce_le_inter
    have hsub3 : goodSet F ∩ S ⊆ ({p, q, u, w} : Finset W).erase z := fun v hv =>
      Finset.mem_erase.2 ⟨(Finset.mem_erase.1 (Finset.mem_inter.1 hv).2).1, hsub4 (Finset.mem_inter.1 hv).1⟩
    have hzm : z ∈ ({p, q, u, w} : Finset W) := by rcases hz_pq with rfl | rfl <;> simp
    have := (Finset.card_le_card hsub3).trans (by rw [Finset.card_erase_of_mem hzm, hc4]); omega
  push Not at hdeg2
  have hdeg3 : ∀ x : W, 3 ≤ F.degree x := fun x => hdeg2 x
  have h2F : IsTwoConnected F := isTwoConnected_of_no_five_good ih F (by omega) (by omega) (by omega) hdeg3 (by omega)
  rcases exists_cut_of_not_isThreeConnected F (by omega) h3F with h0 | h1 | h2
  · rcases h0 with ⟨C, D, ⟨c0, hc0⟩, ⟨d0, hd0⟩, hCD, hun, hno⟩
    have hcov : ∀ x y, F.Adj x y → (x ∈ C ∧ y ∈ C) ∨ (x ∈ D ∧ y ∈ D) := fun x y hxy => by
      rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ x) with hx1 | hx2 <;>
      rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ y) with hy1 | hy2
      · exact Or.inl ⟨hx1, hy1⟩
      · exact (hno x hx1 y hy2 hxy).elim
      · exact (hno y hy1 x hx2 hxy.symm).elim
      · exact Or.inr ⟨hx2, hy2⟩
    have hse := card_edgesIn_union_eq F C D hcov
    rw [hun, edgesIn_univ, Finset.disjoint_iff_inter_eq_empty.1 hCD, card_edgesIn_empty] at hse
    have hsc : C.card + D.card = m := by have := Finset.card_union_of_disjoint hCD; rw [hun, Finset.card_univ, hcard] at this; exact this.symm
    have hC4 : 4 ≤ C.card := card_add_three_le_of_deg_ge hc0 (hdeg3 c0) fun y hy =>
      (Finset.mem_union.1 (hun ▸ Finset.mem_univ y)).resolve_right fun hD => hno c0 hc0 y hD hy
    have hD4 : 4 ≤ D.card := card_add_three_le_of_deg_ge hd0 (hdeg3 d0) fun y hy =>
      (Finset.mem_union.1 (hun ▸ Finset.mem_univ y)).resolve_left fun hC => hno y hC d0 hd0 hy.symm
    by_cases hCd : 2 * C.card - 1 ≤ (edgesIn F C).card
    · exact absurd (dense5_of_set ih (by omega) (by omega) hCd) (by omega)
    by_cases hDd : 2 * D.card - 1 ≤ (edgesIn F D).card
    · exact absurd (dense5_of_set ih (by omega) (by omega) hDd) (by omega)
    have h4C := four_good_of_set (G := F) (S := C) ih (by omega) hC4 (by omega)
    have h4D := four_good_of_set (G := F) (S := D) ih (by omega) hD4 (by omega)
    have hd : Disjoint (goodSet F ∩ C) (goodSet F ∩ D) :=
      Finset.disjoint_left.2 fun x h1 h2 => Finset.disjoint_left.1 hCD (Finset.mem_inter.1 h1).2 (Finset.mem_inter.1 h2).2
    have hleG : ((goodSet F ∩ C) ∪ (goodSet F ∩ D)).card ≤ (goodSet F).card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    rw [Finset.card_union_of_disjoint hd] at hleG; omega
  · rcases h1 with ⟨v, C, D, ⟨c0, hc0⟩, ⟨d0, hd0⟩, hCD, hvC, hvD, hun, hno⟩
    obtain ⟨pw, _, hpw⟩ := (h2F.2 v).2 c0 (Set.mem_compl_singleton_iff.2 (not_mem_of_eq_mem hvC hc0).symm)
      d0 (Set.mem_compl_singleton_iff.2 (not_mem_of_eq_mem hvD hd0).symm)
    obtain ⟨y, hy, r, _, hrsub, hrfirst⟩ := first_hit_in_set pw (Cᶜ : Set W) (fun hm => Finset.disjoint_left.1 hCD hm hd0)
    cases hrev : r.reverse with
    | nil => exact (hy hc0).elim
    | @cons _ s _ hys _ =>
      have hs_r : s ∈ r.support := by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
      have hsC : s ∈ C := by by_contra hns; exact F.ne_of_adj hys (hrfirst s hs_r hns).symm
      have hyv : y ≠ v := Set.mem_compl_singleton_iff.1 (hpw y (hrsub y (Walk.end_mem_support r)))
      have hyD : y ∈ D := (Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩)).resolve_left hy
      exact hno s hsC y hyD hys.symm
  · rcases h2 with ⟨x, y, C, D, hxy, ⟨c0, hc0⟩, ⟨d0, hd0⟩, hCD, hxC, hyC, hxD, hyD, hun, hno⟩
    obtain ⟨hXY_un, hXY_int, hsc, hse⟩ := split_2cut F hxy hCD hun hno
    let X : Finset W := C ∪ {x, y}; let Y : Finset W := D ∪ {x, y}
    change X.card + Y.card = Fintype.card W + 2 at hsc
    change (edgesIn F X).card + (edgesIn F Y).card = F.edgeFinset.card + (if F.Adj x y then 1 else 0) at hse
    rw [hcard] at hsc; rw [he] at hse
    have hX4 : 4 ≤ X.card := card_add_three_le_of_deg_ge (Finset.mem_union_left _ hc0) (hdeg3 c0) fun z hz => by
      by_cases h1 : z = x; · exact Finset.mem_union_right _ (by simp [h1])
      by_cases h2 : z = y; · exact Finset.mem_union_right _ (by simp [h2])
      exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ z⟩⟩)).resolve_right fun hD => hno c0 hc0 z hD hz)
    have hY4 : 4 ≤ Y.card := card_add_three_le_of_deg_ge (Finset.mem_union_left _ hd0) (hdeg3 d0) fun z hz => by
      by_cases h1 : z = x; · exact Finset.mem_union_right _ (by simp [h1])
      by_cases h2 : z = y; · exact Finset.mem_union_right _ (by simp [h2])
      exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ z⟩⟩)).resolve_left fun hC => hno z hC d0 hd0 hz.symm)
    obtain ⟨⟨tC, htC⟩, ⟨tD, htD⟩⟩ := hno2c x y C D hxy ⟨c0, hc0⟩ ⟨d0, hd0⟩ hCD hxC hyC hxD hyD hun hno
    have hside : ∀ {a b : W}, F.Adj a b →
        (a ∈ C → b ∈ X) ∧ (b ∈ C → a ∈ X) ∧ (a ∈ D → b ∈ Y) ∧ (b ∈ D → a ∈ Y) :=
      fun {a b} hab => ⟨
        fun ha => by
          by_cases h1 : b = x; · exact Finset.mem_union_right _ (by simp [h1])
          by_cases h2 : b = y; · exact Finset.mem_union_right _ (by simp [h2])
          exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ b⟩⟩)).resolve_right fun hD => hno a ha b hD hab),
        fun hb => by
          by_cases h1 : a = x; · exact Finset.mem_union_right _ (by simp [h1])
          by_cases h2 : a = y; · exact Finset.mem_union_right _ (by simp [h2])
          exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ a⟩⟩)).resolve_right fun hD => hno b hb a hD hab.symm),
        fun ha => by
          by_cases h1 : b = x; · exact Finset.mem_union_right _ (by simp [h1])
          by_cases h2 : b = y; · exact Finset.mem_union_right _ (by simp [h2])
          exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ b⟩⟩)).resolve_left fun hC => hno b hC a ha hab.symm),
        fun hb => by
          by_cases h1 : a = x; · exact Finset.mem_union_right _ (by simp [h1])
          by_cases h2 : a = y; · exact Finset.mem_union_right _ (by simp [h2])
          exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ a⟩⟩)).resolve_left fun hC => hno a hC b hb hab)⟩
    have hsplit_pairs : (p ∈ X ∧ q ∈ X ∧ u ∈ Y ∧ w ∈ Y ∧ (p ∈ C ∨ q ∈ C) ∧ (u ∈ D ∨ w ∈ D)) ∨
                        (u ∈ X ∧ w ∈ X ∧ p ∈ Y ∧ q ∈ Y ∧ (u ∈ C ∨ w ∈ C) ∧ (p ∈ D ∨ q ∈ D)) := by
      have hcp := Finset.mem_inter.1 htC; have hdp := Finset.mem_inter.1 htD
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcp hdp
      rcases hcp.2 with rfl | rfl | rfl | rfl <;> rcases hdp.2 with rfl | rfl | rfl | rfl
      · exact (Finset.disjoint_left.1 hCD hcp.1 hdp.1).elim
      · exact (hno _ hcp.1 _ hdp.1 he_pq).elim
      · exact Or.inl ⟨Finset.mem_union_left _ hcp.1, (hside he_pq).1 hcp.1, Finset.mem_union_left _ hdp.1, (hside he_uw).2.2.1 hdp.1, Or.inl hcp.1, Or.inl hdp.1⟩
      · exact Or.inl ⟨Finset.mem_union_left _ hcp.1, (hside he_pq).1 hcp.1, (hside he_uw).2.2.2 hdp.1, Finset.mem_union_left _ hdp.1, Or.inl hcp.1, Or.inr hdp.1⟩
      · exact (hno _ hcp.1 _ hdp.1 he_pq.symm).elim
      · exact (Finset.disjoint_left.1 hCD hcp.1 hdp.1).elim
      · exact Or.inl ⟨(hside he_pq).2.1 hcp.1, Finset.mem_union_left _ hcp.1, Finset.mem_union_left _ hdp.1, (hside he_uw).2.2.1 hdp.1, Or.inr hcp.1, Or.inl hdp.1⟩
      · exact Or.inl ⟨(hside he_pq).2.1 hcp.1, Finset.mem_union_left _ hcp.1, (hside he_uw).2.2.2 hdp.1, Finset.mem_union_left _ hdp.1, Or.inr hcp.1, Or.inr hdp.1⟩
      · exact Or.inr ⟨Finset.mem_union_left _ hcp.1, (hside he_uw).1 hcp.1, Finset.mem_union_left _ hdp.1, (hside he_pq).2.2.1 hdp.1, Or.inl hcp.1, Or.inl hdp.1⟩
      · exact Or.inr ⟨Finset.mem_union_left _ hcp.1, (hside he_uw).1 hcp.1, (hside he_pq).2.2.2 hdp.1, Finset.mem_union_left _ hdp.1, Or.inl hcp.1, Or.inr hdp.1⟩
      · exact (Finset.disjoint_left.1 hCD hcp.1 hdp.1).elim
      · exact (hno _ hcp.1 _ hdp.1 he_uw).elim
      · exact Or.inr ⟨(hside he_uw).2.1 hcp.1, Finset.mem_union_left _ hcp.1, Finset.mem_union_left _ hdp.1, (hside he_pq).2.2.1 hdp.1, Or.inr hcp.1, Or.inl hdp.1⟩
      · exact Or.inr ⟨(hside he_uw).2.1 hcp.1, Finset.mem_union_left _ hcp.1, (hside he_pq).2.2.2 hdp.1, Finset.mem_union_left _ hdp.1, Or.inr hcp.1, Or.inr hdp.1⟩
      · exact (hno _ hcp.1 _ hdp.1 he_uw.symm).elim
      · exact (Finset.disjoint_left.1 hCD hcp.1 hdp.1).elim
    have hcard_miss : ∀ {S : Finset W} {t : W}, t ∈ ({p, q, u, w} : Finset W) → t ∉ S →
        (S ∩ ({p, q, u, w} : Finset W)).card ≤ 3 := fun {S t} ht htn => by
      have hs : S ∩ {p, q, u, w} ⊆ ({p, q, u, w} : Finset W).erase t := fun z hz =>
        Finset.mem_erase.2 ⟨fun h => htn (h ▸ (Finset.mem_inter.1 hz).1), (Finset.mem_inter.1 hz).2⟩
      exact (Finset.card_le_card hs).trans (by rw [Finset.card_erase_of_mem ht, hc4])
    -- Case `s_xy = 1`: `goodSet (F[S]) ⊆ goodSet F ∩ S`, and `|S ∩ {p, q, u, w}| ≤ 3`.
    by_cases hxy_adj : F.Adj x y
    · rw [ite_eq_left hxy_adj] at hse
      have hnotX : ∀ {t : W}, t ∈ D → t ∉ X := fun hD hm => by
        rcases Finset.mem_union.1 hm with hC | hxy'
        · exact Finset.disjoint_left.1 hCD hC hD
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
          rcases hxy' with rfl | rfl <;> contradiction
      have hnotY : ∀ {t : W}, t ∈ C → t ∉ Y := fun hC hm => by
        rcases Finset.mem_union.1 hm with hD | hxy'
        · exact Finset.disjoint_left.1 hCD hC hD
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
          rcases hxy' with rfl | rfl <;> contradiction
      have hX3 : (X ∩ ({p, q, u, w} : Finset W)).card ≤ 3 := by
        rcases hsplit_pairs with ⟨_, _, _, _, _, hD'⟩ | ⟨_, _, _, _, _, hD'⟩ <;>
        rcases hD' with h | h <;> exact hcard_miss (by simp) (hnotX h)
      have hY3 : (Y ∩ ({p, q, u, w} : Finset W)).card ≤ 3 := by
        rcases hsplit_pairs with ⟨_, _, _, _, hC', _⟩ | ⟨_, _, _, _, hC', _⟩ <;>
        rcases hC' with h | h <;> exact hcard_miss (by simp) (hnotY h)
      by_cases hXd : 2 * X.card - 2 ≤ (edgesIn F X).card
      · have h4 := four_good_of_set (G := F) (S := X) ih (by omega) hX4 hXd
        have : goodSet F ∩ X ⊆ X ∩ {p, q, u, w} := fun z hz =>
          Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hz).2, hsub4 (Finset.mem_inter.1 hz).1⟩
        have := Finset.card_le_card this; omega
      · have h4 := four_good_of_set (G := F) (S := Y) ih (by omega) hY4 (by omega)
        have : goodSet F ∩ Y ⊆ Y ∩ {p, q, u, w} := fun z hz =>
          Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hz).2, hsub4 (Finset.mem_inter.1 hz).1⟩
        have := Finset.card_le_card this; omega
    -- Case `s_xy = 0`: `e(X^+) + e(Y^+) = (2|X| - 2) + (2|Y| - 2)`.
    rw [ite_eq_right hxy_adj] at hse
    obtain ⟨rX, hrXp, hrXs⟩ := hasPathIn_side_of_isTwoConnected h2F hxy ⟨c0, hc0⟩ ⟨d0, hd0⟩ hCD hxC hyC hxD hyD hun hno
    obtain ⟨rY, hrYp, hrYs⟩ := hasPathIn_side_of_isTwoConnected h2F hxy ⟨d0, hd0⟩ ⟨c0, hc0⟩ hCD.symm hxD hyD hxC hyC (by rw [Finset.union_comm]; exact hun) (fun a ha b hb hab => hno b hb a ha hab.symm)
    have hX_int : ∀ t ∈ rY.support, t ∈ X → t = x ∨ t = y := fun t ht hX => by
      have := hXY_int ▸ Finset.mem_inter.2 ⟨hX, hrYs t ht⟩; simpa using this
    have hY_int : ∀ t ∈ rX.support, t ∈ Y → t = x ∨ t = y := fun t ht hY => by
      have := hXY_int ▸ Finset.mem_inter.2 ⟨hrXs t ht, hY⟩; simpa using this
    have hxX : x ∈ X := Finset.mem_union_right _ (by simp)
    have hyX : y ∈ X := Finset.mem_union_right _ (by simp)
    have hxY : x ∈ Y := Finset.mem_union_right _ (by simp)
    have hyY : y ∈ Y := Finset.mem_union_right _ (by simp)
    have hXe_p : (addEdge (F.induce (X : Set W)) ⟨x, hxX⟩ ⟨y, hyX⟩).edgeFinset.card = (edgesIn F X).card + 1 := by
      have h1 := card_edgeSet_ncard_addEdge (F.induce (X : Set W)) (a := ⟨x, hxX⟩) (b := ⟨y, hyX⟩)
        (fun h => hxy (congrArg Subtype.val h)) hxy_adj
      rw [← ncard_edgeSet_eq_card_edgeFinset, h1, ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_induce_eq_card_edgesIn]
    have hYe_p : (addEdge (F.induce (Y : Set W)) ⟨x, hxY⟩ ⟨y, hyY⟩).edgeFinset.card = (edgesIn F Y).card + 1 := by
      have h1 := card_edgeSet_ncard_addEdge (F.induce (Y : Set W)) (a := ⟨x, hxY⟩) (b := ⟨y, hyY⟩)
        (fun h => hxy (congrArg Subtype.val h)) hxy_adj
      rw [← ncard_edgeSet_eq_card_edgeFinset, h1, ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_induce_eq_card_edgesIn]
    have hX_ft : Fintype.card (X : Set W) = X.card := finset_card_coe_set X
    have hY_ft : Fintype.card (Y : Set W) = Y.card := finset_card_coe_set Y
    have hX_sdiff : X \ {x, y} = C := by
      ext z; simp only [X, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun hC => ⟨Or.inl hC, by rintro (rfl | rfl) <;> contradiction⟩⟩
    have hY_sdiff : Y \ {x, y} = D := by
      ext z; simp only [Y, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun hD => ⟨Or.inl hD, by rintro (rfl | rfl) <;> contradiction⟩⟩
    have hX_card_p : ∀ k : ℕ, 5 ≤ k →
        k ≤ (goodSet (addEdge (F.induce (X : Set W)) ⟨x, hxX⟩ ⟨y, hyX⟩)).card →
        3 ≤ (goodSet F ∩ C).card := fun k _ hk => by
      have := card_good_addEdge_diff_le hxX hyX hxy rY hrYp hX_int; rw [hX_sdiff] at this; omega
    have hY_card_p : ∀ k : ℕ, 5 ≤ k →
        k ≤ (goodSet (addEdge (F.induce (Y : Set W)) ⟨x, hxY⟩ ⟨y, hyY⟩)).card →
        3 ≤ (goodSet F ∩ D).card := fun k _ hk => by
      have := card_good_addEdge_diff_le hxY hyY hxy rX hrXp hY_int; rw [hY_sdiff] at this; omega
    have hC_sub_2 : ∀ {a b : W}, (∀ z ∈ C, z ∈ ({p, q, u, w} : Finset W) → z = a ∨ z = b) →
        (goodSet F ∩ C).card ≤ 2 := fun {a b} h => by
      have hs : goodSet F ∩ C ⊆ {a, b} := fun z hz => by
        rcases h z (Finset.mem_inter.1 hz).2 (hsub4 (Finset.mem_inter.1 hz).1) with rfl | rfl <;> simp
      exact (Finset.card_le_card hs).trans Finset.card_le_two
    have hD_sub_2 : ∀ {a b : W}, (∀ z ∈ D, z ∈ ({p, q, u, w} : Finset W) → z = a ∨ z = b) →
        (goodSet F ∩ D).card ≤ 2 := fun {a b} h => by
      have hs : goodSet F ∩ D ⊆ {a, b} := fun z hz => by
        rcases h z (Finset.mem_inter.1 hz).2 (hsub4 (Finset.mem_inter.1 hz).1) with rfl | rfl <;> simp
      exact (Finset.card_le_card hs).trans Finset.card_le_two
    have hCD_bound : (goodSet F ∩ C).card ≤ 2 ∧ (goodSet F ∩ D).card ≤ 2 := by
      rcases hsplit_pairs with ⟨hpX, hqX, huY, hwY, _, _⟩ | ⟨huX, hwX, hpY, hqY, _, _⟩
      · constructor
        · refine hC_sub_2 (a := p) (b := q) fun z hzC hz4 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
            rcases hz4 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rcases Finset.mem_union.1 huY with hD | hxy' <;> [exact (Finset.disjoint_left.1 hCD hzC hD).elim;
                (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
            · rcases Finset.mem_union.1 hwY with hD | hxy' <;> [exact (Finset.disjoint_left.1 hCD hzC hD).elim;
                (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
        · refine hD_sub_2 (a := u) (b := w) fun z hzD hz4 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
            rcases hz4 with rfl | rfl | rfl | rfl
            · rcases Finset.mem_union.1 hpX with hC | hxy' <;> [exact (Finset.disjoint_left.1 hCD hC hzD).elim;
                (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
            · rcases Finset.mem_union.1 hqX with hC | hxy' <;> [exact (Finset.disjoint_left.1 hCD hC hzD).elim;
                (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
            · exact Or.inl rfl
            · exact Or.inr rfl
      · constructor
        · refine hC_sub_2 (a := u) (b := w) fun z hzC hz4 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
            rcases hz4 with rfl | rfl | rfl | rfl
            · rcases Finset.mem_union.1 hpY with hD | hxy' <;> [exact (Finset.disjoint_left.1 hCD hzC hD).elim;
                (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
            · rcases Finset.mem_union.1 hqY with hD | hxy' <;> [exact (Finset.disjoint_left.1 hCD hzC hD).elim;
                (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
            · exact Or.inl rfl
            · exact Or.inr rfl
        · refine hD_sub_2 (a := p) (b := q) fun z hzD hz4 => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
            rcases hz4 with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rcases Finset.mem_union.1 huX with hC | hxy' <;> [exact (Finset.disjoint_left.1 hCD hC hzD).elim;
                (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
            · rcases Finset.mem_union.1 hwX with hC | hxy' <;> [exact (Finset.disjoint_left.1 hCD hC hzD).elim;
                (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
    by_cases hXdense : 2 * X.card - 1 ≤ (edgesIn F X).card + 1
    · have hX5 : 5 ≤ X.card := by
        by_contra hlt5; have hc4 : X.card = 4 := by omega
        have hb := twice_card_edgeFinset_le (addEdge (F.induce (X : Set W)) ⟨x, hxX⟩ ⟨y, hyX⟩)
        rw [hX_ft, hXe_p, hc4] at hb; norm_num at hb; omega
      have h5 := ih.2 (X : Set W) (addEdge (F.induce (X : Set W)) ⟨x, hxX⟩ ⟨y, hyX⟩) (by rw [hX_ft]; omega) (by rw [hX_ft]; exact hX5) (by rw [hX_ft, hXe_p]; exact hXdense)
      have := hX_card_p 5 (by omega) h5; omega
    by_cases hYdense : 2 * Y.card - 1 ≤ (edgesIn F Y).card + 1
    · have hY5 : 5 ≤ Y.card := by
        by_contra hlt5; have hc4 : Y.card = 4 := by omega
        have hb := twice_card_edgeFinset_le (addEdge (F.induce (Y : Set W)) ⟨x, hxY⟩ ⟨y, hyY⟩)
        rw [hY_ft, hYe_p, hc4] at hb; norm_num at hb; omega
      have h5 := ih.2 (Y : Set W) (addEdge (F.induce (Y : Set W)) ⟨x, hxY⟩ ⟨y, hyY⟩) (by rw [hY_ft]; omega) (by rw [hY_ft]; exact hY5) (by rw [hY_ft, hYe_p]; exact hYdense)
      have := hY_card_p 5 (by omega) h5; omega
    -- Tight case: `e(X^+) = 2|X| - 2` and `e(Y^+) = 2|Y| - 2`!
    have h4X := ih.1.1 (X : Set W) (addEdge (F.induce (X : Set W)) ⟨x, hxX⟩ ⟨y, hyX⟩) (by rw [hX_ft]; omega) (by rw [hX_ft]; exact hX4) (by rw [hX_ft, hXe_p]; omega)
    have h4Y := ih.1.1 (Y : Set W) (addEdge (F.induce (Y : Set W)) ⟨x, hxY⟩ ⟨y, hyY⟩) (by rw [hY_ft]; omega) (by rw [hY_ft]; exact hY4) (by rw [hY_ft, hYe_p]; omega)
    have h2C : 2 ≤ (goodSet F ∩ C).card := by
      have := card_good_addEdge_diff_le hxX hyX hxy rY hrYp hX_int; rw [hX_sdiff] at this; omega
    have h2D : 2 ≤ (goodSet F ∩ D).card := by
      have := card_good_addEdge_diff_le hxY hyY hxy rX hrXp hY_int; rw [hY_sdiff] at this; omega
    -- Helper: recurse on the side `S = As ∪ {x, y}` that contains BOTH `u, w ∈ As`!
    have hrecurse : ∀ {S As Bs : Finset W} (rO : F.Walk x y),
        S = As ∪ {x, y} → As ∪ Bs = (Finset.univ.erase x).erase y → Disjoint As Bs →
        x ∉ As → y ∉ As → 4 ≤ S.card → S.card < m →
        (edgesIn F S).card + 1 = 2 * S.card - 2 →
        rO.IsPath → (∀ t ∈ rO.support, t ∈ S → t = x ∨ t = y) →
        u ∈ As → w ∈ As → (∀ z ∈ As, z ≠ u → z ≠ w → z ∉ ({p, q, u, w} : Finset W)) →
        (∀ a ∈ As, ∀ b ∈ Bs, ¬ F.Adj a b) → False := by
      intro S As Bs rO hS_eq hun_s hABs hxAs hyAs hS4 hSlt hSe rOp rO_int huAs hwAs hmiss_pq hno_s
      have hxS : x ∈ S := hS_eq ▸ Finset.mem_union_right _ (by simp)
      have hyS : y ∈ S := hS_eq ▸ Finset.mem_union_right _ (by simp)
      let x0 : S := ⟨x, hxS⟩; let y0 : S := ⟨y, hyS⟩
      let u0 : S := ⟨u, hS_eq ▸ Finset.mem_union_left _ huAs⟩
      let w0 : S := ⟨w, hS_eq ▸ Finset.mem_union_left _ hwAs⟩
      let Splus : SimpleGraph (S : Set W) := addEdge (F.induce (S : Set W)) x0 y0
      have hS_ft : Fintype.card (S : Set W) = S.card := finset_card_coe_set S
      have hdeg_eq_S : ∀ (a : S), a.val ∈ As → Splus.degree a = F.degree a.val := by
        intro a ha
        have hnb : (Splus.neighborFinset a).image Subtype.val = F.neighborFinset a.val := by
          ext z; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨b, hba, rfl⟩; rw [addEdge_adj] at hba
            rcases hba with h | ⟨h, _⟩
            · exact h
            · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (hxAs (mem_of_eq_mem (congrArg Subtype.val h1 : a.val = x).symm ha)).elim
              · exact (hyAs (mem_of_eq_mem (congrArg Subtype.val h1 : a.val = y).symm ha)).elim
          · intro haz
            have hzS : z ∈ S := by
              rw [hS_eq]
              by_cases h1 : z = x; · exact Finset.mem_union_right _ (by simp [h1])
              by_cases h2 : z = y; · exact Finset.mem_union_right _ (by simp [h2])
              exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun_s ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ z⟩⟩)).resolve_right fun hB => hno_s a.val ha z hB haz)
            exact ⟨⟨z, hzS⟩, (addEdge_adj).2 (Or.inl haz), rfl⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← hnb, Finset.card_image_of_injective _ Subtype.val_injective]
      have hS5 : 5 ≤ S.card := by
        by_contra hlt5; have hS4e : S.card = 4 := by omega
        have hdw_eq := hdeg_eq_S w0 hwAs
        have hle3 : Splus.degree w0 ≤ 3 := by
          have hs : Splus.neighborFinset w0 ⊆ Finset.univ.erase w0 := fun z hz =>
            Finset.mem_erase.2 ⟨(Splus.ne_of_adj ((SimpleGraph.mem_neighborFinset Splus w0 z).1 hz)).symm, Finset.mem_univ z⟩
          calc Splus.degree w0 = (Splus.neighborFinset w0).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
            _ ≤ (Finset.univ.erase w0).card := Finset.card_le_card hs
            _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ w0), Finset.card_univ, Fintype.card_coe S, hS4e]
        have hdw_val : 4 ≤ F.degree w0.val := hdw
        omega
      have hSe_p : Splus.edgeFinset.card = 2 * S.card - 2 := by
        have h1 := card_edgeSet_ncard_addEdge (F.induce (S : Set W)) (a := x0) (b := y0)
          (fun h => hxy (congrArg Subtype.val h)) hxy_adj
        rw [← ncard_edgeSet_eq_card_edgeFinset, h1, ncard_edgeSet_eq_card_edgeFinset,
          card_edgeFinset_induce_eq_card_edgesIn]; omega
      obtain ⟨v, hvG, hv_not⟩ := im S.card hSlt (by omega) (S : Set W) Splus hS_ft hS5 hSe_p
        x0 y0 u0 w0
        (fun h => hxy (congrArg Subtype.val h))
        (fun h => hxAs (mem_of_eq_mem (congrArg Subtype.val h : x = u) huAs))
        (fun h => hxAs (mem_of_eq_mem (congrArg Subtype.val h : x = w) hwAs))
        (fun h => hyAs (mem_of_eq_mem (congrArg Subtype.val h : y = u) huAs))
        (fun h => hyAs (mem_of_eq_mem (congrArg Subtype.val h : y = w) hwAs))
        (fun h => huw (congrArg Subtype.val h))
        (addEdge_adj.2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, fun h => hxy (congrArg Subtype.val h)⟩))
        (addEdge_adj.2 (Or.inl he_uw))
        (fun z hzx hzy => by
          have hzS : z.val ∈ As ∪ {x, y} := hS_eq ▸ z.property
          have hzA : z.val ∈ As := by
            rcases Finset.mem_union.1 hzS with hA | hxy'
            · exact hA
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
              rcases hxy' with h1 | h2
              · exact (hzx (Subtype.ext h1)).elim
              · exact (hzy (Subtype.ext h2)).elim
          rw [hdeg_eq_S z hzA]; exact hdeg3 z.val)
        (by rw [hdeg_eq_S u0 huAs]; exact hdu)
        (by rw [hdeg_eq_S w0 hwAs]; exact hdw)
        (by
          intro a b E1 E2 hab hE1ne hE2ne hE12 haE1 hbE1 haE2 hbE2 hunE hnoE
          have hside_ok : ∀ (E E' : Finset S), E.Nonempty → E'.Nonempty → Disjoint E E' →
              a ∉ E → b ∉ E → a ∉ E' → b ∉ E' →
              E ∪ E' = (Finset.univ.erase a).erase b → (∀ t ∈ E, ∀ s ∈ E', ¬ Splus.Adj t s) →
              (E ∩ ({x0, y0, u0, w0} : Finset S)).Nonempty := by
            intro E E' hEne hE'ne hEE' haE hbE haE' hbE' hunE' hnoE'
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hE_not4 : ∀ z ∈ E, z.val ≠ x ∧ z.val ≠ y ∧ z.val ≠ u ∧ z.val ≠ w := fun z hz => by
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro h; exact Finset.notMem_empty z (hempty ▸ Finset.mem_inter.2 ⟨hz, by simp [show z = x0 from Subtype.ext h]⟩)
              · intro h; exact Finset.notMem_empty z (hempty ▸ Finset.mem_inter.2 ⟨hz, by simp [show z = y0 from Subtype.ext h]⟩)
              · intro h; exact Finset.notMem_empty z (hempty ▸ Finset.mem_inter.2 ⟨hz, by simp [show z = u0 from Subtype.ext h]⟩)
              · intro h; exact Finset.notMem_empty z (hempty ▸ Finset.mem_inter.2 ⟨hz, by simp [show z = w0 from Subtype.ext h]⟩)
            let EW : Finset W := E.image Subtype.val
            let Rest : Finset W := (Finset.univ.erase a.val).erase b.val \ EW
            have hEWne : EW.Nonempty := hEne.image _
            have hRne : Rest.Nonempty := by
              rcases hE'ne with ⟨e', he'⟩
              refine ⟨e'.val, Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨fun h => hbE' (Subtype.ext h ▸ he'),
                Finset.mem_erase.2 ⟨fun h => haE' (Subtype.ext h ▸ he'), Finset.mem_univ _⟩⟩, ?_⟩⟩
              intro hm; rcases Finset.mem_image.1 hm with ⟨e, he, hval⟩
              exact Finset.disjoint_left.1 hEE' he (Subtype.ext hval ▸ he')
            have haEW : a.val ∉ EW := fun hm => by rcases Finset.mem_image.1 hm with ⟨e, he, h⟩; exact haE (Subtype.ext h ▸ he)
            have hbEW : b.val ∉ EW := fun hm => by rcases Finset.mem_image.1 hm with ⟨e, he, h⟩; exact hbE (Subtype.ext h ▸ he)
            have hno_EW : ∀ z ∈ EW, ∀ r ∈ Rest, ¬ F.Adj z r := by
              intro z hz r hr hzr
              rcases Finset.mem_image.1 hz with ⟨e, he, rfl⟩
              have he_not := hE_not4 e he
              have heAs : e.val ∈ As := by
                have heS : e.val ∈ As ∪ {x, y} := hS_eq ▸ e.property
                rcases Finset.mem_union.1 heS with hA | hxy'
                · exact hA
                · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
                  exact (hxy'.elim he_not.1 he_not.2.1).elim
              have hrS : r ∈ S := by
                rw [hS_eq]
                by_cases h1 : r = x; · exact Finset.mem_union_right _ (by simp [h1])
                by_cases h2 : r = y; · exact Finset.mem_union_right _ (by simp [h2])
                exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun_s ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ r⟩⟩)).resolve_right fun hB => hno_s e.val heAs r hB hzr)
              have hr_m := Finset.mem_sdiff.1 hr
              have hr_a : (⟨r, hrS⟩ : S) ≠ a := fun h => (Finset.mem_erase.1 (Finset.mem_of_mem_erase hr_m.1)).1 (congrArg Subtype.val h)
              have hr_b : (⟨r, hrS⟩ : S) ≠ b := fun h => (Finset.mem_erase.1 hr_m.1).1 (congrArg Subtype.val h)
              have hr_nE : (⟨r, hrS⟩ : S) ∉ E := fun hm => hr_m.2 (Finset.mem_image.2 ⟨⟨r, hrS⟩, hm, rfl⟩)
              have hrE' : (⟨r, hrS⟩ : S) ∈ E' :=
                (Finset.mem_union.1 (hunE' ▸ Finset.mem_erase.2 ⟨hr_b, Finset.mem_erase.2 ⟨hr_a, Finset.mem_univ _⟩⟩)).resolve_left hr_nE
              exact hnoE' e he ⟨r, hrS⟩ hrE' (addEdge_adj.2 (Or.inl hzr))
            have hun_R : EW ∪ Rest = (Finset.univ.erase a.val).erase b.val := by
              rw [Finset.union_sdiff_of_subset fun z hz => by
                rcases Finset.mem_image.1 hz with ⟨e, he, rfl⟩
                exact Finset.mem_erase.2 ⟨fun h => hbE (Subtype.ext h ▸ he),
                  Finset.mem_erase.2 ⟨fun h => haE (Subtype.ext h ▸ he), Finset.mem_univ _⟩⟩]
            have h1 := (hno2c a.val b.val EW Rest (fun h => hab (Subtype.ext h)) hEWne hRne
              Finset.disjoint_sdiff haEW hbEW
              (fun hm => (Finset.mem_erase.1 (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 hm).1)).1 rfl)
              (fun hm => (Finset.mem_erase.1 (Finset.mem_sdiff.1 hm).1).1 rfl) hun_R hno_EW).1
            rcases h1 with ⟨z, hz⟩
            rcases Finset.mem_image.1 (Finset.mem_inter.1 hz).1 with ⟨e, he, rfl⟩
            have hz4 := (Finset.mem_inter.1 hz).2; simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
            have hnot4 := hE_not4 e he
            have heAs : e.val ∈ As := by
              have heS : e.val ∈ As ∪ {x, y} := hS_eq ▸ e.property
              rcases Finset.mem_union.1 heS with hA | hxy'
              · exact hA
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'
                exact (hxy'.elim hnot4.1 hnot4.2.1).elim
            exact hmiss_pq e.val heAs hnot4.2.2.1 hnot4.2.2.2 (by simp [hz4])
          exact ⟨hside_ok E1 E2 hE1ne hE2ne hE12 haE1 hbE1 haE2 hbE2 hunE hnoE,
                 hside_ok E2 E1 hE2ne hE1ne hE12.symm haE2 hbE2 haE1 hbE1 (by rw [Finset.union_comm]; exact hunE)
                   (fun t ht s hs hts => hnoE s hs t ht hts.symm)⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
      have hvx : v.val ≠ x := fun h => hv_not.1 (Subtype.ext h)
      have hvy : v.val ≠ y := fun h => hv_not.2.1 (Subtype.ext h)
      have hvu : v.val ≠ u := fun h => hv_not.2.2.1 (Subtype.ext h)
      have hvw : v.val ≠ w := fun h => hv_not.2.2.2 (Subtype.ext h)
      have hvAs : v.val ∈ As := by
        have hvS : v.val ∈ As ∪ {x, y} := hS_eq ▸ v.property
        rcases Finset.mem_union.1 hvS with hA | hxy'
        · exact hA
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy'; exact (hxy'.elim hvx hvy).elim
      have hvF : v.val ∈ goodSet F := good_addEdge_diff_subset hxS hyS hxy rO rOp rO_int v hvG hvx hvy
      exact hmiss_pq v.val hvAs hvu hvw (hsub4 hvF)
    have hX_lt_m : X.card < m := by omega
    have hY_lt_m : Y.card < m := by omega
    have hXe_tight : (edgesIn F X).card + 1 = 2 * X.card - 2 := by
      have : (edgesIn F X).card + (edgesIn F Y).card = 2 * m - 2 := by simpa using hse
      omega
    have hYe_tight : (edgesIn F Y).card + 1 = 2 * Y.card - 2 := by
      have : (edgesIn F X).card + (edgesIn F Y).card = 2 * m - 2 := by simpa using hse
      omega
    -- Deduce both `{p, q} ⊆ C` and `{u, w} ⊆ D` (or swapped) from `h2C` and `h2D`!
    rcases hsplit_pairs with ⟨hpX, hqX, huY, hwY, _, _⟩ | ⟨huX, hwX, hpY, hqY, _, _⟩
    · have hpC : p ∈ C := by
        by_contra hnp
        have hs : goodSet F ∩ C ⊆ {q} := fun z hz => by
          have hz4 := hsub4 (Finset.mem_inter.1 hz).1; have hzC := (Finset.mem_inter.1 hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact (hnp hzC).elim
          · rfl
          · rcases Finset.mem_union.1 huY with hD | hxy' <;> [exact (Finset.disjoint_left.1 hCD hzC hD).elim;
              (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
          · rcases Finset.mem_union.1 hwY with hD | hxy' <;> [exact (Finset.disjoint_left.1 hCD hzC hD).elim;
              (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
        have := (Finset.card_le_card hs).trans (by rw [Finset.card_singleton]); omega
      have hqC : q ∈ C := by
        by_contra hnq
        have hs : goodSet F ∩ C ⊆ {p} := fun z hz => by
          have hz4 := hsub4 (Finset.mem_inter.1 hz).1; have hzC := (Finset.mem_inter.1 hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl
          · rfl
          · exact (hnq hzC).elim
          · rcases Finset.mem_union.1 huY with hD | hxy' <;> [exact (Finset.disjoint_left.1 hCD hzC hD).elim;
              (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
          · rcases Finset.mem_union.1 hwY with hD | hxy' <;> [exact (Finset.disjoint_left.1 hCD hzC hD).elim;
              (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
        have := (Finset.card_le_card hs).trans (by rw [Finset.card_singleton]); omega
      have huD : u ∈ D := by
        by_contra hnu
        have hs : goodSet F ∩ D ⊆ {w} := fun z hz => by
          have hz4 := hsub4 (Finset.mem_inter.1 hz).1; have hzD := (Finset.mem_inter.1 hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact (Finset.disjoint_left.1 hCD hpC hzD).elim
          · exact (Finset.disjoint_left.1 hCD hqC hzD).elim
          · exact (hnu hzD).elim
          · rfl
        have := (Finset.card_le_card hs).trans (by rw [Finset.card_singleton]); omega
      have hwD : w ∈ D := by
        by_contra hnw
        have hs : goodSet F ∩ D ⊆ {u} := fun z hz => by
          have hz4 := hsub4 (Finset.mem_inter.1 hz).1; have hzD := (Finset.mem_inter.1 hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact (Finset.disjoint_left.1 hCD hpC hzD).elim
          · exact (Finset.disjoint_left.1 hCD hqC hzD).elim
          · rfl
          · exact (hnw hzD).elim
        have := (Finset.card_le_card hs).trans (by rw [Finset.card_singleton]); omega
      exact hrecurse rX rfl (by rw [Finset.union_comm]; exact hun) hCD.symm hxD hyD hY4 hY_lt_m hYe_tight hrXp hY_int huD hwD
        (fun z hzD hzu hzw hz4 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
          rcases hz4 with rfl | rfl | rfl | rfl <;> [exact Finset.disjoint_left.1 hCD hpC hzD; exact Finset.disjoint_left.1 hCD hqC hzD; exact hzu rfl; exact hzw rfl])
        (fun a ha b hb hab => hno b hb a ha hab.symm)
    · have hpD : p ∈ D := by
        by_contra hnp
        have hs : goodSet F ∩ D ⊆ {q} := fun z hz => by
          have hz4 := hsub4 (Finset.mem_inter.1 hz).1; have hzD := (Finset.mem_inter.1 hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact (hnp hzD).elim
          · rfl
          · rcases Finset.mem_union.1 huX with hC | hxy' <;> [exact (Finset.disjoint_left.1 hCD hC hzD).elim;
              (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
          · rcases Finset.mem_union.1 hwX with hC | hxy' <;> [exact (Finset.disjoint_left.1 hCD hC hzD).elim;
              (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
        have := (Finset.card_le_card hs).trans (by rw [Finset.card_singleton]); omega
      have hqD : q ∈ D := by
        by_contra hnq
        have hs : goodSet F ∩ D ⊆ {p} := fun z hz => by
          have hz4 := hsub4 (Finset.mem_inter.1 hz).1; have hzD := (Finset.mem_inter.1 hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl
          · rfl
          · exact (hnq hzD).elim
          · rcases Finset.mem_union.1 huX with hC | hxy' <;> [exact (Finset.disjoint_left.1 hCD hC hzD).elim;
              (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
          · rcases Finset.mem_union.1 hwX with hC | hxy' <;> [exact (Finset.disjoint_left.1 hCD hC hzD).elim;
              (simp at hxy'; rcases hxy' with rfl | rfl <;> contradiction)]
        have := (Finset.card_le_card hs).trans (by rw [Finset.card_singleton]); omega
      have huC : u ∈ C := by
        by_contra hnu
        have hs : goodSet F ∩ C ⊆ {w} := fun z hz => by
          have hz4 := hsub4 (Finset.mem_inter.1 hz).1; have hzC := (Finset.mem_inter.1 hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact (Finset.disjoint_left.1 hCD hzC hpD).elim
          · exact (Finset.disjoint_left.1 hCD hzC hqD).elim
          · exact (hnu hzC).elim
          · rfl
        have := (Finset.card_le_card hs).trans (by rw [Finset.card_singleton]); omega
      have hwC : w ∈ C := by
        by_contra hnw
        have hs : goodSet F ∩ C ⊆ {u} := fun z hz => by
          have hz4 := hsub4 (Finset.mem_inter.1 hz).1; have hzC := (Finset.mem_inter.1 hz).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4 ⊢
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact (Finset.disjoint_left.1 hCD hzC hpD).elim
          · exact (Finset.disjoint_left.1 hCD hzC hqD).elim
          · rfl
          · exact (hnw hzC).elim
        have := (Finset.card_le_card hs).trans (by rw [Finset.card_singleton]); omega
      exact hrecurse rY rfl hun hCD hxC hyC hX4 hX_lt_m hXe_tight hrYp hX_int huC hwC
        (fun z hzC hzu hzw hz4 => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
          rcases hz4 with rfl | rfl | rfl | rfl <;> [exact Finset.disjoint_left.1 hCD hzC hpD; exact Finset.disjoint_left.1 hCD hzC hqD; exact hzu rfl; exact hzw rfl])
        hno

set_option maxHeartbeats 1200000 in
/-- In a 3-connected graph `G` with `n ≥ 6`, `e = 2n - 2`, all degree-3 vertices good, and two
adjacent degree-3 vertices `v₁, v₂`, we have `5 ≤ (goodSet G).card`. -/
lemma five_good_of_adj_deg3 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n) (hn6 : 6 ≤ Fintype.card V)
    (he : G.edgeFinset.card = 2 * Fintype.card V - 2)
    (hall_d3 : ∀ v : V, G.degree v = 3 → IsGoodVertex G v)
    {v₁ v₂ : V} (hv1_d : G.degree v₁ = 3) (hv2_d : G.degree v₂ = 3) (hadj12 : G.Adj v₁ v₂) :
    5 ≤ (goodSet G).card := by
  classical
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, hvx1, hvx2, hvx3, hv1_n⟩ := three_neighbors_of_degree_eq_three hv1_d
  have hv2_in : v₂ ∈ ({x₁, x₂, x₃} : Finset V) := hv1_n ▸ (SimpleGraph.mem_neighborFinset G v₁ v₂).2 hadj12
  obtain ⟨b', c', hbc', hvb', hvc', hnb_eq⟩ :
      ∃ b' c' : V, b' ≠ c' ∧ v₂ ≠ b' ∧ v₂ ≠ c' ∧ G.neighborFinset v₁ = {v₂, b', c'} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_in
    rcases hv2_in with rfl | rfl | rfl
    · exact ⟨x₂, x₃, h23, h12, h13, hv1_n⟩
    · exact ⟨x₁, x₃, h13, h12.symm, h23, by rw [hv1_n, Finset.insert_comm]⟩
    · exact ⟨x₁, x₂, h12, h13.symm, h23.symm, hv1_n.trans ((finset_triple_rot _ _ _).trans (finset_triple_rot _ _ _))⟩
  have hv1b' : v₁ ≠ b' := G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v₁ b').1 (hnb_eq.symm ▸ by simp))
  have hv1c' : v₁ ≠ c' := G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v₁ c').1 (hnb_eq.symm ▸ by simp))
  have hv12 : v₁ ≠ v₂ := G.ne_of_adj hadj12
  -- By 3-connectivity (`n ≥ 6`), `v₂` cannot be adjacent to both `b'` and `c'`.
  have hnot_both : ¬ G.Adj v₂ b' ∨ ¬ G.Adj v₂ c' := by
    by_contra h; push Not at h
    have hv2_n : G.neighborFinset v₂ = {v₁, b', c'} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hv2_d, Finset.card_insert_of_notMem (by simp [hv1b', hv1c']), Finset.card_pair hbc'])).symm
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [SimpleGraph.mem_neighborFinset]; rcases ht with rfl | rfl | rfl
      · exact hadj12.symm
      · exact h.1
      · exact h.2
    let R : Finset V := Finset.univ \ ({v₁, v₂, b', c'} : Finset V)
    have hRne : R.Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have : ({v₁, v₂, b', c'} : Finset V).card = 4 := by simp [hv12, hv1b', hv1c', hvb', hvc', hbc']
      omega)
    rcases hRne with ⟨r0, hr0⟩
    have hr0' : r0 ≠ v₁ ∧ r0 ≠ v₂ ∧ r0 ≠ b' ∧ r0 ≠ c' := by
      have := (Finset.mem_sdiff.1 hr0).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this; exact this
    obtain ⟨pw, _, hpw⟩ := (h3.2 b' c').2 v₁ (by simp [hv1b', hv1c']) r0 (by simp [hr0'.2.2.1, hr0'.2.2.2])
    have hno_esc : ∀ w ∈ pw.support, w = v₁ ∨ w = v₂ := by
      intro w hw; revert w hw
      suffices ∀ {s t : V} (q : G.Walk s t), s ∈ ({v₁, v₂} : Finset V) →
          (∀ z ∈ q.support, z ≠ b' ∧ z ≠ c') → t ∈ ({v₁, v₂} : Finset V) by
        intro w hw; have := this (pw.takeUntil w hw) (by simp) fun z hz => by
          have := hpw z (Walk.support_takeUntil_subset_support pw hw hz); simpa using this
        simpa using this
      intro s t q hs hq; induction q with
      | nil => exact hs
      | @cons s m t hsm rest ihq =>
        have hm_bc := hq m (by simp)
        have hm12 : m ∈ ({v₁, v₂} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
          rcases hs with hs1 | hs2
          · have hm_n : m ∈ ({v₂, b', c'} : Finset V) := hnb_eq ▸ (SimpleGraph.mem_neighborFinset G v₁ m).2 (hs1 ▸ hsm)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm_n
            rcases hm_n with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact (hm_bc.1 rfl).elim
            · exact (hm_bc.2 rfl).elim
          · have hm_n : m ∈ ({v₁, b', c'} : Finset V) := hv2_n ▸ (SimpleGraph.mem_neighborFinset G v₂ m).2 (hs2 ▸ hsm)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm_n
            rcases hm_n with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (hm_bc.1 rfl).elim
            · exact (hm_bc.2 rfl).elim
        exact ihq hm12 fun z hz => hq z (by simp [hz])
    have := hno_esc r0 (Walk.end_mem_support pw); exact this.elim hr0'.1 hr0'.2.1
  obtain ⟨b, c, hbc, hvb, hvc, hv1b, hv1c, hv1_nb, hnb_v2b⟩ :
      ∃ b c : V, b ≠ c ∧ v₂ ≠ b ∧ v₂ ≠ c ∧ v₁ ≠ b ∧ v₁ ≠ c ∧
        G.neighborFinset v₁ = {v₂, b, c} ∧ ¬ G.Adj v₂ b := by
    rcases hnot_both with h1 | h2
    · exact ⟨b', c', hbc', hvb', hvc', hv1b', hv1c', hnb_eq, h1⟩
    · exact ⟨c', b', hbc'.symm, hvc', hvb', hv1c', hv1b', by rw [hnb_eq]; ext t; simp [or_comm], h2⟩
  have h1b_adj : G.Adj v₁ b := (SimpleGraph.mem_neighborFinset G v₁ b).1 (hv1_nb.symm ▸ by simp)
  have h1c_adj : G.Adj v₁ c := (SimpleGraph.mem_neighborFinset G v₁ c).1 (hv1_nb.symm ▸ by simp)
  -- Form `H = (G - v₁) + v₂b` on `S = univ.erase v₁`.
  let S : Finset V := Finset.univ.erase v₁
  have hSc : S.card = Fintype.card V - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v₁), Finset.card_univ]
  have hS_ft : Fintype.card (S : Set V) = S.card := finset_card_coe_set S
  let v2s : S := ⟨v₂, Finset.mem_erase.2 ⟨hv12.symm, Finset.mem_univ _⟩⟩
  let bs : S := ⟨b, Finset.mem_erase.2 ⟨hv1b.symm, Finset.mem_univ _⟩⟩
  let cs : S := ⟨c, Finset.mem_erase.2 ⟨hv1c.symm, Finset.mem_univ _⟩⟩
  have hv2bs : v2s ≠ bs := fun h => hvb (congrArg Subtype.val h)
  let H : SimpleGraph (S : Set V) := addEdge (G.induce (S : Set V)) v2s bs
  have hHe : H.edgeFinset.card = 2 * S.card - 2 := by
    have h1 := card_edgeSet_ncard_addEdge (G.induce (S : Set V)) (a := v2s) (b := bs) hv2bs hnb_v2b
    have h2 := card_edgesIn_univ_erase_eq G v₁
    rw [← ncard_edgeSet_eq_card_edgeFinset, h1, ncard_edgeSet_eq_card_edgeFinset]
    change (G.induce (S : Set V)).edgeFinset.card + G.degree v₁ = G.edgeFinset.card at h2
    omega
  let r_v2b : G.Walk v₂ b := .cons hadj12.symm (.cons h1b_adj .nil)
  have hr_v2bp : r_v2b.IsPath := by
    rw [Walk.isPath_def]; simp only [r_v2b, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hv12.symm, hvb⟩, hv1b, not_false⟩
  have hr_v2bi : ∀ t ∈ r_v2b.support, t ∈ S → t = v₂ ∨ t = b := fun t ht hS => by
    simp only [r_v2b, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> [exact Or.inl rfl; exact ((Finset.mem_erase.1 hS).1 rfl).elim; exact Or.inr rfl]
  have hlift_from_H : ∀ (T : Finset S),
      (∀ t ∈ T, t.val ≠ v₂ ∧ t.val ≠ b) →
      3 ≤ (goodSet H ∩ T).card → 5 ≤ (goodSet G).card := by
    intro T hT h3T
    have hsub : (goodSet H ∩ T).image Subtype.val ⊆ goodSet G \ ({v₁, v₂} : Finset V) := by
      intro w hw; rcases Finset.mem_image.1 hw with ⟨t, ht, rfl⟩
      have htn := hT t (Finset.mem_inter.1 ht).2
      exact Finset.mem_sdiff.2
        ⟨good_addEdge_diff_subset v2s.property bs.property hvb r_v2b hr_v2bp hr_v2bi t (Finset.mem_inter.1 ht).1 htn.1 htn.2,
         by simp [(Finset.mem_erase.1 t.property).1, htn.1]⟩
    have h3G : 3 ≤ (goodSet G \ ({v₁, v₂} : Finset V)).card :=
      h3T.trans (by rw [← Finset.card_image_of_injective _ Subtype.val_injective]; exact Finset.card_le_card hsub)
    have h12G : ({v₁, v₂} : Finset V) ⊆ goodSet G := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact (mem_goodSet G _).2 (hall_d3 _ (by assumption))
    have hd : Disjoint (goodSet G \ {v₁, v₂}) ({v₁, v₂} : Finset V) := Finset.sdiff_disjoint
    have hle := Finset.card_le_card (Finset.union_subset (Finset.sdiff_subset : goodSet G \ {v₁, v₂} ⊆ goodSet G) h12G)
    rw [Finset.card_union_of_disjoint hd, Finset.card_pair hv12] at hle; omega
  have hlift_from_H_2 : ∀ (T : Finset S),
      (∀ t ∈ T, t.val ≠ v₂ ∧ t.val ≠ b) →
      2 ≤ (goodSet H ∩ T).card → 3 ≤ (goodSet G ∩ (Finset.univ.erase v₁)).card ∧
      ∀ (y : V), y ∈ goodSet G → y ≠ v₁ → y ≠ v₂ → (∀ t ∈ T, y ≠ t.val) → 5 ≤ (goodSet G).card := by
    intro T hT h2T
    have hsub : (goodSet H ∩ T).image Subtype.val ⊆ goodSet G ∩ (T.image Subtype.val) := by
      intro w hw; rcases Finset.mem_image.1 hw with ⟨t, ht, rfl⟩
      have htn := hT t (Finset.mem_inter.1 ht).2
      exact Finset.mem_inter.2
        ⟨good_addEdge_diff_subset v2s.property bs.property hvb r_v2b hr_v2bp hr_v2bi t (Finset.mem_inter.1 ht).1 htn.1 htn.2,
         Finset.mem_image.2 ⟨t, (Finset.mem_inter.1 ht).2, rfl⟩⟩
    have h2G : 2 ≤ (goodSet G ∩ (T.image Subtype.val)).card :=
      h2T.trans (by rw [← Finset.card_image_of_injective _ Subtype.val_injective]; exact Finset.card_le_card hsub)
    refine ⟨by
      have hsub2 : ({v₁, v₂} : Finset V) ⊆ goodSet G := fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact (mem_goodSet G _).2 (hall_d3 _ hv1_d)
        · exact (mem_goodSet G _).2 (hall_d3 _ hv2_d)
      have hsub_erase : ({v₂} : Finset V) ∪ (goodSet G ∩ T.image Subtype.val) ⊆ goodSet G ∩ Finset.univ.erase v₁ :=
        Finset.union_subset
          (Finset.singleton_subset_iff.2 (Finset.mem_inter.2 ⟨hsub2 (by simp), Finset.mem_erase.2 ⟨hv12.symm, Finset.mem_univ _⟩⟩))
          (fun t ht => Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ht).1, by
            rcases Finset.mem_image.1 (Finset.mem_inter.1 ht).2 with ⟨s, _, rfl⟩; exact s.property⟩)
      have hdisj : Disjoint ({v₂} : Finset V) (goodSet G ∩ T.image Subtype.val) :=
        Finset.disjoint_singleton_left.2 fun hm => by
          rcases Finset.mem_image.1 (Finset.mem_inter.1 hm).2 with ⟨s, hs, hval⟩; exact (hT s hs).1 hval
      have := Finset.card_le_card hsub_erase
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at this
      omega, fun y hy hy1 hy2 hyT => by
      have h3sub : ({v₁, v₂, y} : Finset V) ⊆ goodSet G := fun t ht => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;>
          [exact (mem_goodSet G _).2 (hall_d3 _ hv1_d); exact (mem_goodSet G _).2 (hall_d3 _ hv2_d); exact hy]
      have hd : Disjoint (goodSet G ∩ T.image Subtype.val) ({v₁, v₂, y} : Finset V) :=
        Finset.disjoint_left.2 fun t ht1 ht2 => by
          rcases Finset.mem_image.1 (Finset.mem_inter.1 ht1).2 with ⟨s, hs, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
          rcases ht2 with h | h | h
          · exact (Finset.mem_erase.1 s.property).1 h
          · exact (hT s hs).1 h
          · exact hyT s hs h.symm
      have hc3 : ({v₁, v₂, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv12, hy1.symm]), Finset.card_pair hy2.symm]
      have hle := Finset.card_le_card (Finset.union_subset (Finset.inter_subset_left : goodSet G ∩ T.image Subtype.val ⊆ goodSet G) h3sub)
      rw [Finset.card_union_of_disjoint hd, hc3] at hle; exact (by omega : 5 ≤ (goodSet G).card)⟩
  -- Degree comparison between `H` and `G`.
  have hdeg_H : ∀ (t : S),
      (t = v2s → H.degree t = G.degree v₂) ∧
      (t = bs → H.degree t = G.degree b) ∧
      (t = cs → H.degree t + 1 = G.degree c) ∧
      (t ≠ v2s → t ≠ bs → t ≠ cs → H.degree t = G.degree t.val) := by
    intro t
    have hnb_ind : ∀ (a : S), ((G.induce (S : Set V)).neighborFinset a).image Subtype.val = (G.neighborFinset a.val).erase v₁ := by
      intro a; ext z; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨r, hr, hval⟩ => ⟨hval ▸ (Finset.mem_erase.1 r.property).1, hval ▸ hr⟩,
             fun ⟨hz1, haz⟩ => ⟨⟨z, Finset.mem_erase.2 ⟨hz1, Finset.mem_univ _⟩⟩, haz, rfl⟩⟩
    have hdeg_ind : ∀ (a : S), (G.induce (S : Set V)).degree a + (if G.Adj a.val v₁ then 1 else 0) = G.degree a.val := by
      intro a; rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, hnb_ind]
      by_cases ha1 : G.Adj a.val v₁
      · rw [ite_eq_left ha1, Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G a.val v₁).2 ha1)]
      · rw [ite_eq_right ha1, Finset.erase_eq_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using ha1)]; omega
    have hdeg_add : ∀ (a : S), H.degree a = (G.induce (S : Set V)).degree a + (if a = v2s ∨ a = bs then 1 else 0) := by
      intro a; rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      by_cases ha2 : a = v2s
      · subst ha2; have : H.neighborFinset v2s = insert bs ((G.induce (S : Set V)).neighborFinset v2s) := by
          ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
          rw [addEdge_adj]
          constructor
          · rintro (h | ⟨h, _⟩)
            · exact Or.inr h
            · rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
              · exact Or.inl rfl
              · exact (hv2bs h1).elim
          · rintro (rfl | h)
            · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hv2bs⟩
            · exact Or.inl h
        rw [this, Finset.card_insert_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using hnb_v2b), ite_eq_left (Or.inl rfl)]
      · by_cases hab : a = bs
        · subst hab; have : H.neighborFinset bs = insert v2s ((G.induce (S : Set V)).neighborFinset bs) := by
            ext z; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert]
            rw [addEdge_adj]
            constructor
            · rintro (h | ⟨h, _⟩)
              · exact Or.inr h
              · rcases h with ⟨h1, _⟩ | ⟨_, rfl⟩
                · exact (hv2bs h1.symm).elim
                · exact Or.inl rfl
            · rintro (rfl | h)
              · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hv2bs.symm⟩
              · exact Or.inl h
          rw [this, Finset.card_insert_of_notMem (by simpa [SimpleGraph.mem_neighborFinset] using fun h => hnb_v2b h.symm), ite_eq_left (Or.inr rfl)]
        · have : H.neighborFinset a = (G.induce (S : Set V)).neighborFinset a := by
            ext z; simp only [SimpleGraph.mem_neighborFinset]
            rw [addEdge_adj]
            constructor
            · rintro (h | ⟨h, _⟩)
              · exact h
              · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact (ha2 h1).elim
                · exact (hab h1).elim
            · exact Or.inl
          rw [this, ite_eq_right (by simp [ha2, hab])]; omega
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h1 h2 h3' => ?_⟩
    · subst h; have hi := hdeg_ind v2s; have ha := hdeg_add v2s; rw [ite_eq_left (Or.inl rfl)] at ha; rw [ite_eq_left hadj12.symm] at hi; exact (by change (G.induce (S : Set V)).degree v2s + 1 = G.degree v₂ at hi; omega)
    · subst h; have hi := hdeg_ind bs; have ha := hdeg_add bs; rw [ite_eq_left (Or.inr rfl)] at ha; rw [ite_eq_left h1b_adj.symm] at hi; exact (by change (G.induce (S : Set V)).degree bs + 1 = G.degree b at hi; omega)
    · subst h; have hi := hdeg_ind cs; have ha := hdeg_add cs
      rw [ite_eq_right (by simp [show cs ≠ v2s from fun h => hvc (congrArg Subtype.val h).symm, show cs ≠ bs from fun h => hbc (congrArg Subtype.val h).symm])] at ha
      rw [ite_eq_left h1c_adj.symm] at hi; exact (by change (G.induce (S : Set V)).degree cs + 1 = G.degree c at hi; omega)
    · have := hdeg_ind t; have := hdeg_add t
      rw [ite_eq_right (by simp [h1, h2])] at this
      have hn1 : ¬ G.Adj t.val v₁ := fun had => by
        have hm := hv1_nb ▸ (SimpleGraph.mem_neighborFinset G v₁ t.val).2 had.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact h1 (Subtype.ext h)
        · exact h2 (Subtype.ext h)
        · exact h3' (Subtype.ext h)
      rw [ite_eq_right hn1] at *; omega
  -- If `G.degree c = 3`, delete `c` from `H` to get 4 good vertices in `H - c`, hence 2 outside `{v₂, b}`, + `{v₁, v₂, c}` = 5!
  by_cases hcd3 : G.degree c = 3
  · let Sc : Finset S := Finset.univ.erase cs
    have hScc : Sc.card = S.card - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ cs), Finset.card_univ, Fintype.card_coe S]
    have hSc_ft : Fintype.card (Sc : Set S) = Sc.card := finset_card_coe_set Sc
    have hSce : (H.induce (Sc : Set S)).edgeFinset.card + H.degree cs = H.edgeFinset.card := card_edgesIn_univ_erase_eq H cs
    have h4 := (ih.1.1 (Sc : Set S) (H.induce (Sc : Set S)) (by rw [hSc_ft]; omega) (by rw [hSc_ft]; omega)
      (by have := (hdeg_H cs).2.2.1 rfl; rw [hSc_ft]; omega)).trans card_goodSet_induce_le_inter
    have hsubH : goodSet H ∩ Sc ⊆ goodSet H := Finset.inter_subset_left
    have h2 : 2 ≤ (goodSet H ∩ (Sc \ {v2s, bs})).card := by
      have hsd := Finset.card_sdiff_add_card_inter (goodSet H ∩ Sc) ({v2s, bs} : Finset S)
      have hle2 : ((goodSet H ∩ Sc) ∩ {v2s, bs}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      have : (goodSet H ∩ Sc) \ {v2s, bs} ⊆ goodSet H ∩ (Sc \ {v2s, bs}) := fun t ht => by
        rcases Finset.mem_sdiff.1 ht with ⟨h1, h2'⟩
        exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h1).1, Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 h1).2, h2'⟩⟩
      exact (by omega : 2 ≤ ((goodSet H ∩ Sc) \ {v2s, bs}).card).trans (Finset.card_le_card this)
    exact (hlift_from_H_2 (Sc \ {v2s, bs}) (fun t ht => by
      have := (Finset.mem_sdiff.1 ht).2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
      exact ⟨fun h => this.1 (Subtype.ext h), fun h => this.2 (Subtype.ext h)⟩) h2).2
      c ((mem_goodSet G c).2 (hall_d3 c hcd3)) hv1c.symm hvc.symm
      (fun t ht heq => (Finset.mem_erase.1 (Finset.mem_sdiff.1 ht).1).1 (Subtype.ext heq.symm))
  -- Now `δ(H) ≥ 3`!
  have hdeg3_H : ∀ t : S, 3 ≤ H.degree t := fun t => by
    have h3g := three_le_degree_of_isThreeConnected h3
    by_cases h1 : t = v2s; · rw [(hdeg_H t).1 h1]; exact h3g v₂
    by_cases h2 : t = bs; · rw [(hdeg_H t).2.1 h2]; exact h3g b
    by_cases h3' : t = cs; · have := (hdeg_H t).2.2.1 h3'; have := h3g c; omega
    rw [(hdeg_H t).2.2.2 h1 h2 h3']; exact h3g t.val
  -- If `H` is 3-connected, `P1_indep` on `H` gives `3 ≤ |goodSet H \ {v₂, b}|`, + `{v₁, v₂}` = 5!
  by_cases h3H : IsThreeConnected H
  · rcases ih.1.2.1 (S : Set V) H (by rw [hS_ft]; omega) h3H (by rw [hS_ft]; omega) (by rw [hS_ft]; exact hHe) with h5 | hind
    · have hsd := Finset.card_sdiff_add_card_inter (goodSet H) ({v2s, bs} : Finset S)
      have hle2 : (goodSet H ∩ {v2s, bs}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      exact hlift_from_H (Finset.univ \ {v2s, bs})
        (fun t ht => by have := (Finset.mem_sdiff.1 ht).2; simp at this; exact ⟨fun h => this.1 (Subtype.ext h), fun h => this.2 (Subtype.ext h)⟩)
        (by
          have : goodSet H \ {v2s, bs} ⊆ goodSet H ∩ (Finset.univ \ {v2s, bs}) := fun t ht => by
            rcases Finset.mem_sdiff.1 ht with ⟨h1, h2⟩; exact Finset.mem_inter.2 ⟨h1, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h2⟩⟩
          exact (by omega : 3 ≤ (goodSet H \ {v2s, bs}).card).trans (Finset.card_le_card this))
    · have h4H := ih.1.1 (S : Set V) H (by rw [hS_ft]; omega) (by rw [hS_ft]; omega) (by rw [hS_ft]; omega)
      have hle1 : (goodSet H ∩ {v2s, bs}).card ≤ 1 := by
        by_contra hgt
        have heq : goodSet H ∩ {v2s, bs} = {v2s, bs} :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [Finset.card_pair hv2bs]; omega)
        exact hind v2s (Finset.mem_inter.1 (heq.symm ▸ Finset.mem_insert_self v2s _)).1 bs (Finset.mem_inter.1 (heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self bs))).1
          (addEdge_adj.2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hv2bs⟩))
      have hsd := Finset.card_sdiff_add_card_inter (goodSet H) ({v2s, bs} : Finset S)
      exact hlift_from_H (Finset.univ \ {v2s, bs})
        (fun t ht => by have := (Finset.mem_sdiff.1 ht).2; simp at this; exact ⟨fun h => this.1 (Subtype.ext h), fun h => this.2 (Subtype.ext h)⟩)
        (by
          have : goodSet H \ {v2s, bs} ⊆ goodSet H ∩ (Finset.univ \ {v2s, bs}) := fun t ht => by
            rcases Finset.mem_sdiff.1 ht with ⟨h1, h2⟩; exact Finset.mem_inter.2 ⟨h1, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h2⟩⟩
          exact (by omega : 3 ≤ (goodSet H \ {v2s, bs}).card).trans (Finset.card_le_card this))
  -- Now `H` is not 3-connected; assume `goodSet G < 5` for contradiction so we can get `IsTwoConnected H`!
  by_contra hlt5
  have h5_of_H : (goodSet H).card < 5 → False := fun hHlt5 => by
    -- Actually prove `H` is 2-connected directly from `IsThreeConnected G` (a 1-cut `t` of `H` gives a 2-cut `{t, v₁}` of `G`)!
    have h2H : IsTwoConnected H := by
      refine ⟨by rw [hS_ft]; omega, fun t => ?_⟩
      by_contra hnotc
      have hne_t : (Finset.univ.erase t).Nonempty :=
        Finset.card_pos.1 (by rw [Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, hS_ft]; omega)
      obtain ⟨A, B, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, hun_t, hno_t⟩ :=
        partition_of_not_isConnectedSet H (Finset.univ.erase t) hne_t
          (by rw [show ((Finset.univ.erase t : Finset S) : Set S) = {t}ᶜ by ext w; simp]; exact hnotc)
      have hno_vb : (v2s ∈ A ∧ bs ∈ B) ∨ (bs ∈ A ∧ v2s ∈ B) → False := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact hno_t v2s h1 bs h2 (addEdge_adj.2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hv2bs⟩))
        · exact hno_t bs h1 v2s h2 (addEdge_adj.2 (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hv2bs.symm⟩))
      -- Therefore WLOG `cs ∈ B`, and `v2s, bs ∉ B` — wait `{t, v₁}` separates `A` (no `c`!) from `B` if `c ∉ A`!
      have hcut_G : ∀ (P Q : Finset S), P.Nonempty → Q.Nonempty → Disjoint P Q →
          t ∉ P → t ∉ Q → P ∪ Q = (Finset.univ.erase t) →
          (∀ x ∈ P, ∀ y ∈ Q, ¬ H.Adj x y) → (∀ x ∈ P, x.val ≠ c) → False := by
        intro P Q ⟨p0, hp0⟩ ⟨q0, hq0⟩ hPQ htP htQ hunPQ hnoPQ hno_c
        obtain ⟨pw, _, hpw⟩ := (h3.2 t.val v₁).2 p0.val
          (by simp [show p0.val ≠ t.val from fun h => htP (Subtype.ext h ▸ hp0), (Finset.mem_erase.1 p0.property).1])
          q0.val
          (by simp [show q0.val ≠ t.val from fun h => htQ (Subtype.ext h ▸ hq0), (Finset.mem_erase.1 q0.property).1])
        have hstay : ∀ {s r : V} (q : G.Walk s r), s ∈ P.image Subtype.val →
            (∀ z ∈ q.support, z ≠ t.val ∧ z ≠ v₁) → r ∈ P.image Subtype.val := by
          intro s r q hs hq; induction q with
          | nil => exact hs
          | @cons s m r hsm rest ihq =>
            rcases Finset.mem_image.1 hs with ⟨p, hp, rfl⟩
            have hm := hq m (by simp)
            have hmS : m ∈ S := Finset.mem_erase.2 ⟨hm.2, Finset.mem_univ _⟩
            have hm_t : (⟨m, hmS⟩ : S) ≠ t := fun h => hm.1 (congrArg Subtype.val h)
            have hmP : (⟨m, hmS⟩ : S) ∈ P :=
              (Finset.mem_union.1 (hunPQ ▸ Finset.mem_erase.2 ⟨hm_t, Finset.mem_univ _⟩)).resolve_right
                fun hmQ => hnoPQ p hp ⟨m, hmS⟩ hmQ (addEdge_adj.2 (Or.inl hsm))
            exact ihq (Finset.mem_image.2 ⟨⟨m, hmS⟩, hmP, rfl⟩) fun z hz => hq z (by simp [hz])
        have hqP := hstay pw (Finset.mem_image.2 ⟨p0, hp0, rfl⟩) fun z hz => by simpa using hpw z hz
        rcases Finset.mem_image.1 hqP with ⟨p, hp, hval⟩
        exact Finset.disjoint_left.1 hPQ hp (Subtype.ext hval ▸ hq0)
      by_cases hcA : cs ∈ A
      · exact hcut_G B A ⟨b0, hb0⟩ ⟨a0, ha0⟩ hAB.symm
          (fun hm => (Finset.mem_erase.1 (hun_t ▸ Finset.mem_union_right A hm)).1 rfl)
          (fun hm => (Finset.mem_erase.1 (hun_t ▸ Finset.mem_union_left B hm)).1 rfl)
          (by rw [Finset.union_comm]; exact hun_t) (fun x hx y hy hxy => hno_t y hy x hx hxy.symm)
          (fun x hx hxc => Finset.disjoint_left.1 hAB hcA ((show x = cs from Subtype.ext hxc) ▸ hx))
      · exact hcut_G A B ⟨a0, ha0⟩ ⟨b0, hb0⟩ hAB
          (fun hm => (Finset.mem_erase.1 (hun_t ▸ Finset.mem_union_left B hm)).1 rfl)
          (fun hm => (Finset.mem_erase.1 (hun_t ▸ Finset.mem_union_right A hm)).1 rfl)
          hun_t hno_t (fun x hx hxc => hcA ((show x = cs from Subtype.ext hxc) ▸ hx))
    rcases exists_cut_of_not_isThreeConnected H (by rw [hS_ft]; omega) h3H with h0 | h1 | h2
    · rcases h0 with ⟨A, B, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, hun, hno⟩
      have hcov : ∀ x y, H.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := fun x y hxy => by
        rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ x) with hx1 | hx2 <;>
        rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ y) with hy1 | hy2
        · exact Or.inl ⟨hx1, hy1⟩
        · exact (hno x hx1 y hy2 hxy).elim
        · exact (hno y hy1 x hx2 hxy.symm).elim
        · exact Or.inr ⟨hx2, hy2⟩
      have hse := card_edgesIn_union_eq H A B hcov
      rw [hun, edgesIn_univ, Finset.disjoint_iff_inter_eq_empty.1 hAB, card_edgesIn_empty] at hse
      have hsc : A.card + B.card = S.card := by have := Finset.card_union_of_disjoint hAB; rw [hun, Finset.card_univ, hS_ft] at this; exact this.symm
      have hA4 : 4 ≤ A.card := card_add_three_le_of_deg_ge ha0 (hdeg3_H a0) fun y hy =>
        (Finset.mem_union.1 (hun ▸ Finset.mem_univ y)).resolve_right fun hB => hno a0 ha0 y hB hy
      have hB4 : 4 ≤ B.card := card_add_three_le_of_deg_ge hb0 (hdeg3_H b0) fun y hy =>
        (Finset.mem_union.1 (hun ▸ Finset.mem_univ y)).resolve_left fun hA => hno y hA b0 hb0 hy.symm
      by_cases hAd : 2 * A.card - 1 ≤ (edgesIn H A).card
      · exact absurd (dense5_of_set ih (by omega) (by omega) hAd) (by omega)
      by_cases hBd : 2 * B.card - 1 ≤ (edgesIn H B).card
      · exact absurd (dense5_of_set ih (by omega) (by omega) hBd) (by omega)
      have h4A := four_good_of_set (G := H) (S := A) ih (by omega) hA4 (by omega)
      have h4B := four_good_of_set (G := H) (S := B) ih (by omega) hB4 (by omega)
      have hd : Disjoint (goodSet H ∩ A) (goodSet H ∩ B) :=
        Finset.disjoint_left.2 fun x h1 h2 => Finset.disjoint_left.1 hAB (Finset.mem_inter.1 h1).2 (Finset.mem_inter.1 h2).2
      have hleG : ((goodSet H ∩ A) ∪ (goodSet H ∩ B)).card ≤ (goodSet H).card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      rw [Finset.card_union_of_disjoint hd] at hleG; omega
    · rcases h1 with ⟨t, A, B, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, htA, htB, hun, hno⟩
      obtain ⟨pw, _, hpw⟩ := (h2H.2 t).2 a0 (Set.mem_compl_singleton_iff.2 (not_mem_of_eq_mem htA ha0).symm)
        b0 (Set.mem_compl_singleton_iff.2 (not_mem_of_eq_mem htB hb0).symm)
      obtain ⟨y, hy, r, _, hrsub, hrfirst⟩ := first_hit_in_set pw (Aᶜ : Set S) (fun hm => Finset.disjoint_left.1 hAB hm hb0)
      cases hrev : r.reverse with
      | nil => exact (hy ha0).elim
      | @cons _ s _ hys _ =>
        have hs_r : s ∈ r.support := by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
        have hsA : s ∈ A := by by_contra hns; exact H.ne_of_adj hys (hrfirst s hs_r hns).symm
        have hyt : y ≠ t := Set.mem_compl_singleton_iff.1 (hpw y (hrsub y (Walk.end_mem_support r)))
        have hyB : y ∈ B := (Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hyt, Finset.mem_univ y⟩)).resolve_left hy
        exact hno s hsA y hyB hys.symm
    · rcases h2 with ⟨p, q, A0, B0, hpq, hA0ne, hB0ne, hAB0, hpA0, hqA0, hpB0, hqB0, hun0, hno0⟩
      -- Orient `(A, B)` so `A` meets `{v₂, b}` and `B` avoids `{v₂, b}` (and contains `c`)!
      have horient : ∃ (A B : Finset S), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
          p ∉ A ∧ q ∉ A ∧ p ∉ B ∧ q ∉ B ∧ A ∪ B = (Finset.univ.erase p).erase q ∧
          (∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) ∧
          (v2s ∈ A ∨ bs ∈ A) ∧ v2s ∉ B ∧ bs ∉ B ∧ cs ∈ B := by
        have hno_split_vb : ¬ ((v2s ∈ A0 ∧ bs ∈ B0) ∨ (bs ∈ A0 ∧ v2s ∈ B0)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hno0 v2s h1 bs h2 (addEdge_adj.2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hv2bs⟩))
          · exact hno0 bs h1 v2s h2 (addEdge_adj.2 (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hv2bs.symm⟩))
        have hno_cut_c : ∀ (P Q : Finset S), P.Nonempty → Q.Nonempty → Disjoint P Q →
            p ∉ P → q ∉ P → p ∉ Q → q ∉ Q → P ∪ Q = (Finset.univ.erase p).erase q →
            (∀ a ∈ P, ∀ b ∈ Q, ¬ H.Adj a b) → v2s ∉ P → bs ∉ P → cs ∉ P → False := by
          intro P Q ⟨p0, hp0⟩ ⟨q0, hq0⟩ hPQ hpP hqP hpQ hqQ hunPQ hnoPQ hvP hbP hcP
          obtain ⟨pw, _, hpw⟩ := (h3.2 p.val q.val).2 p0.val
            (by simp [show p0.val ≠ p.val from fun h => hpP (Subtype.ext h ▸ hp0), show p0.val ≠ q.val from fun h => hqP (Subtype.ext h ▸ hp0)])
            q0.val
            (by simp [show q0.val ≠ p.val from fun h => hpQ (Subtype.ext h ▸ hq0), show q0.val ≠ q.val from fun h => hqQ (Subtype.ext h ▸ hq0)])
          have hstay : ∀ {s r : V} (w : G.Walk s r), s ∈ P.image Subtype.val →
              (∀ z ∈ w.support, z ≠ p.val ∧ z ≠ q.val) → r ∈ P.image Subtype.val := by
            intro s r w hs hw; induction w with
            | nil => exact hs
            | @cons s m r hsm rest ihw =>
              rcases Finset.mem_image.1 hs with ⟨a, ha, rfl⟩
              have hm1 : m ≠ v₁ := fun h => by
                have := hv1_nb ▸ (SimpleGraph.mem_neighborFinset G v₁ a.val).2 (h ▸ hsm.symm)
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h' | h' | h'
                · exact hvP ((show a = v2s from Subtype.ext h') ▸ ha)
                · exact hbP ((show a = bs from Subtype.ext h') ▸ ha)
                · exact hcP ((show a = cs from Subtype.ext h') ▸ ha)
              have hmS : m ∈ S := Finset.mem_erase.2 ⟨hm1, Finset.mem_univ _⟩
              have hm_pq := hw m (by simp)
              have hmP : (⟨m, hmS⟩ : S) ∈ P :=
                (Finset.mem_union.1 (hunPQ ▸ Finset.mem_erase.2 ⟨fun h => hm_pq.2 (congrArg Subtype.val h),
                  Finset.mem_erase.2 ⟨fun h => hm_pq.1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩)).resolve_right
                  fun hmQ => hnoPQ a ha ⟨m, hmS⟩ hmQ (addEdge_adj.2 (Or.inl hsm))
              exact ihw (Finset.mem_image.2 ⟨⟨m, hmS⟩, hmP, rfl⟩) fun z hz => hw z (by simp [hz])
          have hqP := hstay pw (Finset.mem_image.2 ⟨p0, hp0, rfl⟩) fun z hz => by simpa using hpw z hz
          rcases Finset.mem_image.1 hqP with ⟨a, ha, hval⟩
          exact Finset.disjoint_left.1 hPQ ha (Subtype.ext hval ▸ hq0)
        have hno_pq_eq : ¬ ({p, q} : Finset S) = {v2s, bs} := fun heq => by
          have hp_vb : p = v2s ∨ p = bs := by
            have hm : p ∈ ({v2s, bs} : Finset S) := heq ▸ by simp
            simpa using hm
          have hq_vb : q = v2s ∨ q = bs := by
            have hm : q ∈ ({v2s, bs} : Finset S) := heq ▸ by simp
            simpa using hm
          have hside_fail : ∀ (P Q : Finset S), P.Nonempty → Q.Nonempty → Disjoint P Q →
              p ∉ P → q ∉ P → p ∉ Q → q ∉ Q → P ∪ Q = (Finset.univ.erase p).erase q →
              (∀ a ∈ P, ∀ b ∈ Q, ¬ H.Adj a b) → cs ∉ P → False := fun P Q hP hQ hPQ hpP hqP hpQ hqQ hunPQ hnoPQ hcP =>
            hno_cut_c P Q hP hQ hPQ hpP hqP hpQ hqQ hunPQ hnoPQ
              (fun hm => by rcases hp_vb with rfl | rfl <;> rcases hq_vb with rfl | rfl <;>
                first | exact (hpq rfl).elim | exact hpP hm | exact hqP hm)
              (fun hm => by rcases hp_vb with rfl | rfl <;> rcases hq_vb with rfl | rfl <;>
                first | exact (hpq rfl).elim | exact hpP hm | exact hqP hm) hcP
          by_cases hcA : cs ∈ A0
          · exact hside_fail B0 A0 hB0ne hA0ne hAB0.symm hpB0 hqB0 hpA0 hqA0 (by rw [Finset.union_comm]; exact hun0)
              (fun a ha b hb hab => hno0 b hb a ha hab.symm) (fun h => Finset.disjoint_left.1 hAB0 hcA h)
          · exact hside_fail A0 B0 hA0ne hB0ne hAB0 hpA0 hqA0 hpB0 hqB0 hun0 hno0 hcA
        have hvb_not_pq : (v2s ≠ p ∧ v2s ≠ q) ∨ (bs ≠ p ∧ bs ≠ q) := by
          by_contra h; push Not at h
          have h1 : v2s = p ∨ v2s = q := by by_cases hp' : v2s = p; exact Or.inl hp'; exact Or.inr (h.1 hp')
          have h2 : bs = p ∨ bs = q := by by_cases hp' : bs = p; exact Or.inl hp'; exact Or.inr (h.2 hp')
          exact hno_pq_eq (by
            ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases h1 with h1' | h1' <;> rcases h2 with h2' | h2'
            · exact (hv2bs (h1'.trans h2'.symm)).elim
            · rw [h1', h2']
            · rw [h1', h2']; exact or_comm
            · exact (hv2bs (h1'.trans h2'.symm)).elim)
        have hno_all_same : ∀ (P Q : Finset S), P.Nonempty → Q.Nonempty → Disjoint P Q →
            p ∉ P → q ∉ P → p ∉ Q → q ∉ Q → P ∪ Q = (Finset.univ.erase p).erase q →
            (∀ a ∈ P, ∀ b ∈ Q, ¬ H.Adj a b) →
            (v2s ∈ P ∨ bs ∈ P) → v2s ∉ Q → bs ∉ Q → cs ∈ Q := by
          intro P Q hP hQ hPQ hpP hqP hpQ hqQ hunPQ hnoPQ hvbP hvQ hbQ
          by_contra hcQ
          have hv1_in_P : ∀ {s r : V} (w : G.Walk s r), s ∈ Q.image Subtype.val →
              (∀ z ∈ w.support, z ≠ p.val ∧ z ≠ q.val) → r ∈ Q.image Subtype.val := by
            intro s r w hs hw; induction w with
            | nil => exact hs
            | @cons s m r hsm rest ihw =>
              rcases Finset.mem_image.1 hs with ⟨a, ha, rfl⟩
              have hm1 : m ≠ v₁ := fun h => by
                have := hv1_nb ▸ (SimpleGraph.mem_neighborFinset G v₁ a.val).2 (h ▸ hsm.symm)
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h' | h' | h'
                · exact hvQ ((show a = v2s from Subtype.ext h') ▸ ha)
                · exact hbQ ((show a = bs from Subtype.ext h') ▸ ha)
                · exact hcQ ((show a = cs from Subtype.ext h') ▸ ha)
              have hmS : m ∈ S := Finset.mem_erase.2 ⟨hm1, Finset.mem_univ _⟩
              have hm_pq := hw m (by simp)
              have hmQ : (⟨m, hmS⟩ : S) ∈ Q :=
                (Finset.mem_union.1 (hunPQ ▸ Finset.mem_erase.2 ⟨fun h => hm_pq.2 (congrArg Subtype.val h),
                  Finset.mem_erase.2 ⟨fun h => hm_pq.1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩)).resolve_left
                  fun hmP => hnoPQ ⟨m, hmS⟩ hmP a ha (addEdge_adj.2 (Or.inl hsm.symm))
              exact ihw (Finset.mem_image.2 ⟨⟨m, hmS⟩, hmQ, rfl⟩) fun z hz => hw z (by simp [hz])
          rcases hP with ⟨p0, hp0⟩; rcases hQ with ⟨q0, hq0⟩
          obtain ⟨pw, _, hpw⟩ := (h3.2 p.val q.val).2 q0.val
            (by simp [show q0.val ≠ p.val from fun h => hpQ (Subtype.ext h ▸ hq0), show q0.val ≠ q.val from fun h => hqQ (Subtype.ext h ▸ hq0)])
            p0.val
            (by simp [show p0.val ≠ p.val from fun h => hpP (Subtype.ext h ▸ hp0), show p0.val ≠ q.val from fun h => hqP (Subtype.ext h ▸ hp0)])
          rcases Finset.mem_image.1 (hv1_in_P pw (Finset.mem_image.2 ⟨q0, hq0, rfl⟩) fun z hz => by simpa using hpw z hz) with ⟨a, ha, hval⟩
          exact Finset.disjoint_left.1 hPQ hp0 (Subtype.ext hval ▸ ha)
        by_cases hA_vb : v2s ∈ A0 ∨ bs ∈ A0
        · have hvB : v2s ∉ B0 := fun h => by
            rcases hA_vb with h1 | h1
            · -- Wait: `v2s ∈ A0` and `v2s ∈ B0` contradicts `Disjoint A0 B0`!
              exact Finset.disjoint_left.1 hAB0 h1 h
            · exact hno_split_vb (Or.inr ⟨h1, h⟩)
          have hbB : bs ∉ B0 := fun h => by
            rcases hA_vb with h1 | h1
            · exact hno_split_vb (Or.inl ⟨h1, h⟩)
            · exact Finset.disjoint_left.1 hAB0 h1 h
          have hcB := hno_all_same A0 B0 hA0ne hB0ne hAB0 hpA0 hqA0 hpB0 hqB0 hun0 hno0 hA_vb hvB hbB
          exact ⟨A0, B0, hA0ne, hB0ne, hAB0, hpA0, hqA0, hpB0, hqB0, hun0, hno0, hA_vb, hvB, hbB, hcB⟩
        · push Not at hA_vb
          have hB_vb : v2s ∈ B0 ∨ bs ∈ B0 := by
            rcases hvb_not_pq with h | h
            · exact Or.inl ((Finset.mem_union.1 (hun0 ▸ Finset.mem_erase.2 ⟨h.2, Finset.mem_erase.2 ⟨h.1, Finset.mem_univ _⟩⟩)).resolve_left hA_vb.1)
            · exact Or.inr ((Finset.mem_union.1 (hun0 ▸ Finset.mem_erase.2 ⟨h.2, Finset.mem_erase.2 ⟨h.1, Finset.mem_univ _⟩⟩)).resolve_left hA_vb.2)
          have hcA := hno_all_same B0 A0 hB0ne hA0ne hAB0.symm hpB0 hqB0 hpA0 hqA0 (by rw [Finset.union_comm]; exact hun0)
            (fun a ha b hb hab => hno0 b hb a ha hab.symm) hB_vb hA_vb.1 hA_vb.2
          exact ⟨B0, A0, hB0ne, hA0ne, hAB0.symm, hpB0, hqB0, hpA0, hqA0, by rw [Finset.union_comm]; exact hun0,
            fun a ha b hb hab => hno0 b hb a ha hab.symm, hB_vb, hA_vb.1, hA_vb.2, hcA⟩
      obtain ⟨A, B, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, hpA, hqA, hpB, hqB, hun, hno, hvbA, hvB, hbB, hcB⟩ := horient
      obtain ⟨hXY_un, hXY_int, hsc, hse⟩ := split_2cut H hpq hAB hun hno
      let X : Finset S := A ∪ {p, q}; let Y : Finset S := B ∪ {p, q}
      change X.card + Y.card = Fintype.card S + 2 at hsc
      change (edgesIn H X).card + (edgesIn H Y).card = H.edgeFinset.card + (if H.Adj p q then 1 else 0) at hse
      have hX4 : 4 ≤ X.card := card_add_three_le_of_deg_ge (Finset.mem_union_left _ ha0) (hdeg3_H a0) fun z hz => by
        by_cases h1 : z = p; · exact Finset.mem_union_right _ (by simp [h1])
        by_cases h2 : z = q; · exact Finset.mem_union_right _ (by simp [h2])
        exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ z⟩⟩)).resolve_right fun hB => hno a0 ha0 z hB hz)
      have hY4 : 4 ≤ Y.card := card_add_three_le_of_deg_ge (Finset.mem_union_left _ hb0) (hdeg3_H b0) fun z hz => by
        by_cases h1 : z = p; · exact Finset.mem_union_right _ (by simp [h1])
        by_cases h2 : z = q; · exact Finset.mem_union_right _ (by simp [h2])
        exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ z⟩⟩)).resolve_left fun hA => hno z hA b0 hb0 hz.symm)
      have hv2X : v2s ∈ X := by
        rcases hvbA with h | h; · exact Finset.mem_union_left _ h
        · by_cases h1 : v2s = p; · exact Finset.mem_union_right _ (by simp [h1])
          by_cases h2 : v2s = q; · exact Finset.mem_union_right _ (by simp [h2])
          exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩⟩)).resolve_right hvB)
      have hbX : bs ∈ X := by
        rcases hvbA with h | h
        · by_cases h1 : bs = p; · exact Finset.mem_union_right _ (by simp [h1])
          by_cases h2 : bs = q; · exact Finset.mem_union_right _ (by simp [h2])
          exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩⟩)).resolve_right hbB)
        · exact Finset.mem_union_left _ h
      have hno_vb_pq : ¬ ((v2s ∈ ({p, q} : Finset S)) ∧ (bs ∈ ({p, q} : Finset S))) := by
        rintro ⟨hv, hb⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hv hb
        rcases hvbA with hA | hA
        · rcases hv with rfl | rfl <;> [exact hpA hA; exact hqA hA]
        · rcases hb with rfl | rfl <;> [exact hpA hA; exact hqA hA]
      -- Note `goodSet (H[Y]) ⊆ goodSet G ∩ Y` (`H[Y] = G[Y]` since `v₂, b` are not both in `Y`!)
      have hHY_to_G : ∀ (y : Y), y ∈ goodSet (H.induce (Y : Set S)) → y.val.val ∈ goodSet G := by
        intro y hy
        let f : (H.induce (Y : Set S)) →g G :=
          { toFun := fun t => t.val.val
            map_rel' := by
              intro t1 t2 h12; rw [SimpleGraph.induce_adj, addEdge_adj] at h12
              rcases h12 with h | ⟨h, _⟩
              · exact h
              · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact (hno_vb_pq ⟨(Finset.mem_union.1 t1.property).resolve_left (fun hB => hvB (h1 ▸ hB)) |> fun hp' => h1 ▸ hp',
                    (Finset.mem_union.1 t2.property).resolve_left (fun hB => hbB (h2 ▸ hB)) |> fun hp' => h2 ▸ hp'⟩).elim
                · exact (hno_vb_pq ⟨(Finset.mem_union.1 t2.property).resolve_left (fun hB => hvB (h2 ▸ hB)) |> fun hp' => h2 ▸ hp',
                    (Finset.mem_union.1 t1.property).resolve_left (fun hB => hbB (h1 ▸ hB)) |> fun hp' => h1 ▸ hp'⟩).elim }
        exact (mem_goodSet G _).2 (isGoodVertex_of_embedding f (fun t1 t2 h => Subtype.ext (Subtype.ext h)) ((mem_goodSet _ y).1 hy))
      -- Case 1: `e(H[Y]) ≥ 2|Y| - 2` ⇒ `4 ≤ |goodSet (H[Y])| ≤ |goodSet G ∩ Y|`, at most 1 of `{v₂, b}` in `Y`!
      have hY_ft : Fintype.card (Y : Set S) = Y.card := finset_card_coe_set Y
      have hX_ft : Fintype.card (X : Set S) = X.card := finset_card_coe_set X
      have hSc_eq : Fintype.card S = S.card := Fintype.card_coe S
      by_cases hYe : 2 * Y.card - 2 ≤ (edgesIn H Y).card
      · have h4Y := ih.1.1 (Y : Set S) (H.induce (Y : Set S)) (by rw [hY_ft]; omega) (by rw [hY_ft]; exact hY4)
          (by rw [card_edgeFinset_induce_eq_card_edgesIn, hY_ft]; exact hYe)
        let f : (Y : Set S) ↪ V := ⟨fun t => t.val.val, fun t1 t2 h => Subtype.ext (Subtype.ext h)⟩
        have h4G : 4 ≤ ((goodSet (H.induce (Y : Set S))).image f).card := by
          rw [Finset.card_image_of_injective _ f.injective]; exact h4Y
        have hsubG : (goodSet (H.induce (Y : Set S))).image f ⊆ goodSet G := fun z hz => by
          rcases Finset.mem_image.1 hz with ⟨t, ht, rfl⟩; exact hHY_to_G t ht
        have hv1_out : v₁ ∉ (goodSet (H.induce (Y : Set S))).image f := fun hm => by
          rcases Finset.mem_image.1 hm with ⟨t, _, h⟩; exact (Finset.mem_erase.1 t.val.property).1 h
        have h5 : 5 ≤ ((goodSet (H.induce (Y : Set S))).image f ∪ {v₁}).card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hv1_out), Finset.card_singleton]; omega
        exact absurd (h5.trans (Finset.card_le_card (Finset.union_subset hsubG (by simp [(mem_goodSet G v₁).2 (hall_d3 v₁ hv1_d)])))) (by omega)
      -- Case 2: `e(H[X]) ≥ 2|X| - 1` ⇒ `5 ≤ |goodSet (H[X])|` ⇒ `3 ≤ |goodSet (H[X]) \ {v₂, b}|`, + `{v₁, v₂}` = 5!
      by_cases hXe1 : 2 * X.card - 1 ≤ (edgesIn H X).card
      · have hX5 : 5 ≤ X.card := by
          by_contra hlt5; have hb := card_edgesIn_le_choose2 H X; have hc4 : X.card = 4 := by omega
          rw [hc4] at hb hXe1; simp at hb hXe1; omega
        have h5X := (ih.2 (X : Set S) (H.induce (X : Set S)) (by rw [hX_ft]; omega) (by rw [hX_ft]; exact hX5)
          (by rw [card_edgeFinset_induce_eq_card_edgesIn, hX_ft]; exact hXe1)).trans card_goodSet_induce_le_inter
        have hsd := Finset.card_sdiff_add_card_inter (goodSet H ∩ X) ({v2s, bs} : Finset S)
        have hle2 : ((goodSet H ∩ X) ∩ {v2s, bs}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        exact absurd (hlift_from_H (X \ {v2s, bs})
          (fun t ht => by have := (Finset.mem_sdiff.1 ht).2; simp at this; exact ⟨fun h => this.1 (Subtype.ext h), fun h => this.2 (Subtype.ext h)⟩)
          (by
            have : (goodSet H ∩ X) \ {v2s, bs} ⊆ goodSet H ∩ (X \ {v2s, bs}) := fun t ht => by
              rcases Finset.mem_sdiff.1 ht with ⟨h1, h2⟩; exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h1).1, Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 h1).2, h2⟩⟩
            exact (by omega : 3 ≤ ((goodSet H ∩ X) \ {v2s, bs}).card).trans (Finset.card_le_card this))) (by omega)
      -- Case 3: `e(H[X]) = 2|X| - 2` ⇒ `2` in `X \ {v₂, b}` + `{v₁, v₂}` = `4`, AND degree sum on `B` gives `∃ y ∈ B, deg_G(y) = 3`!
      by_cases hXe0 : (edgesIn H X).card = 2 * X.card - 2
      · have h4X := (ih.1.1 (X : Set S) (H.induce (X : Set S)) (by rw [hX_ft]; omega) (by rw [hX_ft]; exact hX4)
          (by rw [card_edgeFinset_induce_eq_card_edgesIn, hX_ft]; omega)).trans card_goodSet_induce_le_inter
        have h2X : 2 ≤ (goodSet H ∩ (X \ {v2s, bs})).card := by
          have hsd := Finset.card_sdiff_add_card_inter (goodSet H ∩ X) ({v2s, bs} : Finset S)
          have hle2 : ((goodSet H ∩ X) ∩ {v2s, bs}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
          have : (goodSet H ∩ X) \ {v2s, bs} ⊆ goodSet H ∩ (X \ {v2s, bs}) := fun t ht => by
            rcases Finset.mem_sdiff.1 ht with ⟨h1, h2⟩; exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 h1).1, Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 h1).2, h2⟩⟩
          exact (by omega : 2 ≤ ((goodSet H ∩ X) \ {v2s, bs}).card).trans (Finset.card_le_card this)
        -- Show `∃ y ∈ B, G.degree y = 3` by degree sum on `B`!
        let kB : ℕ := (B.filter (fun t => H.Adj t p)).card + (B.filter (fun t => H.Adj t q)).card
        have hkB_ge2 : 2 ≤ kB := by
          have hne_p : (B.filter (fun t => H.Adj t p)).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            obtain ⟨pw, _, hpw⟩ := (h3.2 q.val v₁).2 b0.val
              (by simp [show b0.val ≠ q.val from fun h => hqB (Subtype.ext h ▸ hb0), (Finset.mem_erase.1 b0.property).1])
              a0.val
              (by simp [show a0.val ≠ q.val from fun h => hqA (Subtype.ext h ▸ ha0), (Finset.mem_erase.1 a0.property).1])
            have hstay : ∀ {s r : V} (w : G.Walk s r), s ∈ B.image Subtype.val →
                (∀ z ∈ w.support, z ≠ q.val ∧ z ≠ v₁) → r ∈ B.image Subtype.val := by
              intro s r w hs hw; induction w with
              | nil => exact hs
              | @cons s m r hsm rest ihw =>
                rcases Finset.mem_image.1 hs with ⟨t, ht, rfl⟩
                have hm := hw m (by simp)
                have hmS : m ∈ S := Finset.mem_erase.2 ⟨hm.2, Finset.mem_univ _⟩
                have hmp : (⟨m, hmS⟩ : S) ≠ p := fun h =>
                  Finset.notMem_empty t (hemp ▸ Finset.mem_filter.2 ⟨ht, addEdge_adj.2 (Or.inl (h ▸ hsm))⟩)
                have hmq : (⟨m, hmS⟩ : S) ≠ q := fun h => hm.1 (congrArg Subtype.val h)
                have hmB : (⟨m, hmS⟩ : S) ∈ B :=
                  (Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hmq, Finset.mem_erase.2 ⟨hmp, Finset.mem_univ _⟩⟩)).resolve_left
                    fun hmA => hno ⟨m, hmS⟩ hmA t ht (addEdge_adj.2 (Or.inl hsm.symm))
                exact ihw (Finset.mem_image.2 ⟨⟨m, hmS⟩, hmB, rfl⟩) fun z hz => hw z (by simp [hz])
            rcases Finset.mem_image.1 (hstay pw (Finset.mem_image.2 ⟨b0, hb0, rfl⟩) fun z hz => by simpa using hpw z hz) with ⟨t, ht, hval⟩
            exact Finset.disjoint_left.1 hAB ha0 (Subtype.ext hval ▸ ht)
          have hne_q : (B.filter (fun t => H.Adj t q)).Nonempty := by
            by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
            obtain ⟨pw, _, hpw⟩ := (h3.2 p.val v₁).2 b0.val
              (by simp [show b0.val ≠ p.val from fun h => hpB (Subtype.ext h ▸ hb0), (Finset.mem_erase.1 b0.property).1])
              a0.val
              (by simp [show a0.val ≠ p.val from fun h => hpA (Subtype.ext h ▸ ha0), (Finset.mem_erase.1 a0.property).1])
            have hstay : ∀ {s r : V} (w : G.Walk s r), s ∈ B.image Subtype.val →
                (∀ z ∈ w.support, z ≠ p.val ∧ z ≠ v₁) → r ∈ B.image Subtype.val := by
              intro s r w hs hw; induction w with
              | nil => exact hs
              | @cons s m r hsm rest ihw =>
                rcases Finset.mem_image.1 hs with ⟨t, ht, rfl⟩
                have hm := hw m (by simp)
                have hmS : m ∈ S := Finset.mem_erase.2 ⟨hm.2, Finset.mem_univ _⟩
                have hmp : (⟨m, hmS⟩ : S) ≠ p := fun h => hm.1 (congrArg Subtype.val h)
                have hmq : (⟨m, hmS⟩ : S) ≠ q := fun h =>
                  Finset.notMem_empty t (hemp ▸ Finset.mem_filter.2 ⟨ht, addEdge_adj.2 (Or.inl (h ▸ hsm))⟩)
                have hmB : (⟨m, hmS⟩ : S) ∈ B :=
                  (Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hmq, Finset.mem_erase.2 ⟨hmp, Finset.mem_univ _⟩⟩)).resolve_left
                    fun hmA => hno ⟨m, hmS⟩ hmA t ht (addEdge_adj.2 (Or.inl hsm.symm))
                exact ihw (Finset.mem_image.2 ⟨⟨m, hmS⟩, hmB, rfl⟩) fun z hz => hw z (by simp [hz])
            rcases Finset.mem_image.1 (hstay pw (Finset.mem_image.2 ⟨b0, hb0, rfl⟩) fun z hz => by simpa using hpw z hz) with ⟨t, ht, hval⟩
            exact Finset.disjoint_left.1 hAB ha0 (Subtype.ext hval ▸ ht)
          have h1 := Finset.card_pos.2 hne_p; have h2 := Finset.card_pos.2 hne_q; omega
        have he_B_split : (edgesIn H B).card + kB + (if H.Adj p q then 1 else 0) = (edgesIn H Y).card := by
          have hsum_deg : ∑ t ∈ B, H.degree t = 2 * (edgesIn H B).card + kB := by
            have h1 : ∀ t ∈ B, H.degree t = (H.neighborFinset t ∩ B).card +
                (if H.Adj t p then 1 else 0) + (if H.Adj t q then 1 else 0) := by
              intro t ht
              have hsub : H.neighborFinset t ⊆ B ∪ {p, q} := fun z hz => by
                by_cases h1 : z = p; · exact Finset.mem_union_right _ (by simp [h1])
                by_cases h2 : z = q; · exact Finset.mem_union_right _ (by simp [h2])
                exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ z⟩⟩)).resolve_left
                  fun hzA => hno z hzA t ht ((SimpleGraph.mem_neighborFinset H t z).1 hz).symm)
              have hpart : H.neighborFinset t = (H.neighborFinset t ∩ B) ∪ (H.neighborFinset t ∩ {p, q}) := by
                ext z; simp only [Finset.mem_union, Finset.mem_inter]
                exact ⟨fun hz => by rcases Finset.mem_union.1 (hsub hz) with h | h; exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, h⟩,
                  fun h => h.elim And.left And.left⟩
              have hd : Disjoint (H.neighborFinset t ∩ B) (H.neighborFinset t ∩ {p, q}) :=
                Finset.disjoint_left.2 fun z h1 h2 => by
                  have h2' := (Finset.mem_inter.1 h2).2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2'
                  rcases h2' with rfl | rfl <;> [exact hpB (Finset.mem_inter.1 h1).2; exact hqB (Finset.mem_inter.1 h1).2]
              have hpair : (H.neighborFinset t ∩ {p, q}).card = (if H.Adj t p then 1 else 0) + (if H.Adj t q then 1 else 0) := by
                have heq : H.neighborFinset t ∩ {p, q} = (if H.Adj t p then {p} else ∅) ∪ (if H.Adj t q then {q} else ∅) := by
                  ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
                  constructor
                  · rintro ⟨hz, rfl | rfl⟩ <;> [exact Or.inl (by simp [hz]); exact Or.inr (by simp [hz])]
                  · rintro (h | h) <;> split_ifs at h with ha <;> simp at h <;> subst h <;> simp [ha]
                have hd2 : Disjoint (if H.Adj t p then ({p} : Finset S) else ∅) (if H.Adj t q then {q} else ∅) :=
                  Finset.disjoint_left.2 fun z h1 h2 => by
                    by_cases hp1 : H.Adj t p <;> by_cases hq1 : H.Adj t q
                    · rw [ite_eq_left hp1] at h1; rw [ite_eq_left hq1] at h2
                      exact hpq ((Finset.mem_singleton.1 h1).symm.trans (Finset.mem_singleton.1 h2))
                    · rw [ite_eq_right hq1] at h2; exact (Finset.notMem_empty _ h2).elim
                    · rw [ite_eq_right hp1] at h1; exact (Finset.notMem_empty _ h1).elim
                    · rw [ite_eq_right hp1] at h1; exact (Finset.notMem_empty _ h1).elim
                rw [heq, Finset.card_union_of_disjoint hd2]; by_cases hp1 : H.Adj t p <;> by_cases hq1 : H.Adj t q <;> simp [hp1, hq1]
              calc H.degree t = (H.neighborFinset t).card := (SimpleGraph.card_neighborFinset_eq_degree H t).symm
                _ = ((H.neighborFinset t ∩ B) ∪ (H.neighborFinset t ∩ {p, q})).card := congrArg Finset.card hpart
                _ = (H.neighborFinset t ∩ B).card + (H.neighborFinset t ∩ {p, q}).card := Finset.card_union_of_disjoint hd
                _ = (H.neighborFinset t ∩ B).card + (if H.Adj t p then 1 else 0) + (if H.Adj t q then 1 else 0) := by rw [hpair]; omega
            rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hhs : ∑ t ∈ B, (H.neighborFinset t ∩ B).card = 2 * (edgesIn H B).card := by
              have heq := (H.induce (B : Set S)).sum_degrees_eq_twice_card_edges
              rw [card_edgeFinset_induce_eq_card_edgesIn] at heq
              rw [← heq]
              refine Finset.sum_bij (fun t ht => (⟨t, ht⟩ : B)) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h) (fun x _ => ⟨x.val, x.property, rfl⟩) fun t ht => ?_
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have : ((H.induce (B : Set S)).neighborFinset ⟨t, ht⟩).image Subtype.val = H.neighborFinset t ∩ B := by
                ext z; simp only [Finset.mem_image, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
                exact ⟨fun ⟨r, hr, hval⟩ => ⟨hval ▸ hr, hval ▸ r.property⟩, fun ⟨h1, h2⟩ => ⟨⟨z, h2⟩, h1, rfl⟩⟩
              rw [← this, Finset.card_image_of_injective _ Subtype.val_injective]
            rw [hhs, Finset.sum_boole, Finset.sum_boole]; simp [kB]; omega
          let Ep : Finset (Sym2 S) := (B.filter (fun t => H.Adj t p)).image (fun t => s(t, p))
          let Eq : Finset (Sym2 S) := (B.filter (fun t => H.Adj t q)).image (fun t => s(t, q))
          have hEp_c : Ep.card = (B.filter (fun t => H.Adj t p)).card :=
            Finset.card_image_of_injOn fun x hx y _ h => by
              rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
              · exact h
              · exact (hpB (h ▸ (Finset.mem_filter.1 hx).1)).elim
          have hEq_c : Eq.card = (B.filter (fun t => H.Adj t q)).card :=
            Finset.card_image_of_injOn fun x hx y _ h => by
              rw [Sym2.eq_iff] at h; rcases h with ⟨h, _⟩ | ⟨h, _⟩
              · exact h
              · exact (hqB (h ▸ (Finset.mem_filter.1 hx).1)).elim
          have hunE : edgesIn H Y = edgesIn H B ∪ Ep ∪ Eq ∪ edgesIn H {p, q} := by
            ext e; induction e using Sym2.ind with | _ a b =>
            simp only [mem_edgesIn, Finset.mem_union, Ep, Eq, Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨hab, hsub⟩
              have ha := hsub a (by simp); have hb := hsub b (by simp)
              simp only [Y, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with haB | rfl | rfl <;> rcases hb with hbB | rfl | rfl
              · exact Or.inl (Or.inl (Or.inl ⟨hab, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> assumption⟩))
              · exact Or.inl (Or.inl (Or.inr ⟨a, ⟨haB, hab⟩, rfl⟩))
              · exact Or.inl (Or.inr ⟨a, ⟨haB, hab⟩, rfl⟩)
              · exact Or.inl (Or.inl (Or.inr ⟨b, ⟨hbB, hab.symm⟩, Sym2.eq_swap⟩))
              · exact (H.loopless.irrefl _ hab).elim
              · exact Or.inr ⟨hab, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> simp⟩
              · exact Or.inl (Or.inr ⟨b, ⟨hbB, hab.symm⟩, Sym2.eq_swap⟩)
              · exact Or.inr ⟨hab, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> simp⟩
              · exact (H.loopless.irrefl _ hab).elim
            · rintro (((⟨hab, hs⟩ | ⟨t, ⟨ht, htp⟩, heq⟩) | ⟨t, ⟨ht, htq⟩, heq⟩) | ⟨hab, hs⟩)
              · exact ⟨hab, fun t ht => Finset.mem_union_left _ (hs t ht)⟩
              · rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨htp, fun z hz => by rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp [Y, ht]⟩
                · exact ⟨htp.symm, fun z hz => by rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp [Y, ht]⟩
              · rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨htq, fun z hz => by rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp [Y, ht]⟩
                · exact ⟨htq.symm, fun z hz => by rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> simp [Y, ht]⟩
              · exact ⟨hab, fun t ht => Finset.mem_union_right _ (hs t ht)⟩
          have hd1 : Disjoint (edgesIn H B) Ep := Finset.disjoint_left.2 fun e h1 h2 => by
            rcases Finset.mem_image.1 h2 with ⟨t, _, rfl⟩; exact hpB ((mem_edgesIn H B _).1 h1 |>.2 p (by simp))
          have hd2 : Disjoint (edgesIn H B ∪ Ep) Eq := Finset.disjoint_union_left.2
            ⟨Finset.disjoint_left.2 fun e h1 h2 => by
              rcases Finset.mem_image.1 h2 with ⟨t, _, rfl⟩; exact hqB ((mem_edgesIn H B _).1 h1 |>.2 q (by simp)),
             Finset.disjoint_left.2 fun e h1 h2 => by
              rcases Finset.mem_image.1 h1 with ⟨t1, ht1, rfl⟩; rcases Finset.mem_image.1 h2 with ⟨t2, ht2, heq⟩
              rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨h, _⟩
              · exact hpq h.symm
              · exact hpB (h ▸ (Finset.mem_filter.1 ht2).1)⟩
          have hd3 : Disjoint (edgesIn H B ∪ Ep ∪ Eq) (edgesIn H {p, q}) := Finset.disjoint_union_left.2
            ⟨Finset.disjoint_union_left.2
              ⟨Finset.disjoint_left.2 fun e h1 h2 => by
                induction e using Sym2.ind with | _ a _ =>
                have := (mem_edgesIn H {p, q} _).1 h2 |>.2 a (by simp); simp at this
                rcases this with rfl | rfl <;> [exact hpB ((mem_edgesIn H B _).1 h1 |>.2 _ (by simp)); exact hqB ((mem_edgesIn H B _).1 h1 |>.2 _ (by simp))],
               Finset.disjoint_left.2 fun e h1 h2 => by
                rcases Finset.mem_image.1 h1 with ⟨t, ht, rfl⟩
                have := (mem_edgesIn H {p, q} _).1 h2 |>.2 t (by simp); simp at this
                rcases this with rfl | rfl <;> [exact hpB (Finset.mem_filter.1 ht).1; exact hqB (Finset.mem_filter.1 ht).1]⟩,
             Finset.disjoint_left.2 fun e h1 h2 => by
              rcases Finset.mem_image.1 h1 with ⟨t, ht, rfl⟩
              have := (mem_edgesIn H {p, q} _).1 h2 |>.2 t (by simp); simp at this
              rcases this with rfl | rfl <;> [exact hpB (Finset.mem_filter.1 ht).1; exact hqB (Finset.mem_filter.1 ht).1]⟩
          rw [hunE, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
            hEp_c, hEq_c, card_edgesIn_pair H hpq]; dsimp only [kB]; omega
        have hY_c : Y.card = B.card + 2 := by
          rw [Finset.card_union_of_disjoint (by simp [hpB, hqB]), Finset.card_pair hpq]
        have hdeg_sum_B : ∑ t ∈ B, G.degree t.val = 2 * (edgesIn H B).card + kB + 1 := by
          have h1 : ∀ t ∈ B, G.degree t.val = H.degree t + (if t = cs then 1 else 0) := fun t ht => by
            by_cases htc : t = cs
            · rw [ite_eq_left htc, (hdeg_H t).2.2.1 htc, htc]
            · rw [ite_eq_right htc, (hdeg_H t).2.2.2 (fun h => hvB (h ▸ ht)) (fun h => hbB (h ▸ ht)) htc]; omega
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_boole]
          have hcs_f : (B.filter (fun t => t = cs)).card = 1 := by
            have : B.filter (fun t => t = cs) = {cs} := by ext t; simp only [Finset.mem_filter, Finset.mem_singleton]; exact ⟨And.right, fun h => ⟨h ▸ hcB, h⟩⟩
            rw [this, Finset.card_singleton]
          have hH_sum : ∑ t ∈ B, H.degree t = 2 * (edgesIn H B).card + kB := by
            -- Exact same computation as above
            have h1' : ∀ t ∈ B, H.degree t = (H.neighborFinset t ∩ B).card +
                (if H.Adj t p then 1 else 0) + (if H.Adj t q then 1 else 0) := fun t ht => by
              have hsub : H.neighborFinset t ⊆ B ∪ {p, q} := fun z hz => by
                by_cases h1 : z = p; · exact Finset.mem_union_right _ (by simp [h1])
                by_cases h2 : z = q; · exact Finset.mem_union_right _ (by simp [h2])
                exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ z⟩⟩)).resolve_left
                  fun hzA => hno z hzA t ht ((SimpleGraph.mem_neighborFinset H t z).1 hz).symm)
              have hpart : H.neighborFinset t = (H.neighborFinset t ∩ B) ∪ (H.neighborFinset t ∩ {p, q}) := by
                ext z; simp only [Finset.mem_union, Finset.mem_inter]
                exact ⟨fun hz => by rcases Finset.mem_union.1 (hsub hz) with h | h; exact Or.inl ⟨hz, h⟩; exact Or.inr ⟨hz, h⟩,
                  fun h => h.elim And.left And.left⟩
              have hd : Disjoint (H.neighborFinset t ∩ B) (H.neighborFinset t ∩ {p, q}) :=
                Finset.disjoint_left.2 fun z h1 h2 => by
                  have h2' := (Finset.mem_inter.1 h2).2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2'
                  rcases h2' with rfl | rfl <;> [exact hpB (Finset.mem_inter.1 h1).2; exact hqB (Finset.mem_inter.1 h1).2]
              have hpair : (H.neighborFinset t ∩ {p, q}).card = (if H.Adj t p then 1 else 0) + (if H.Adj t q then 1 else 0) := by
                have heq : H.neighborFinset t ∩ {p, q} = (if H.Adj t p then {p} else ∅) ∪ (if H.Adj t q then {q} else ∅) := by
                  ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
                  constructor
                  · rintro ⟨hz, rfl | rfl⟩ <;> [exact Or.inl (by simp [hz]); exact Or.inr (by simp [hz])]
                  · rintro (h | h) <;> split_ifs at h with ha <;> simp at h <;> subst h <;> simp [ha]
                have hd2 : Disjoint (if H.Adj t p then ({p} : Finset S) else ∅) (if H.Adj t q then {q} else ∅) :=
                  Finset.disjoint_left.2 fun z h1 h2 => by
                    by_cases hp1 : H.Adj t p <;> by_cases hq1 : H.Adj t q
                    · rw [ite_eq_left hp1] at h1; rw [ite_eq_left hq1] at h2
                      exact hpq ((Finset.mem_singleton.1 h1).symm.trans (Finset.mem_singleton.1 h2))
                    · rw [ite_eq_right hq1] at h2; exact (Finset.notMem_empty _ h2).elim
                    · rw [ite_eq_right hp1] at h1; exact (Finset.notMem_empty _ h1).elim
                    · rw [ite_eq_right hp1] at h1; exact (Finset.notMem_empty _ h1).elim
                rw [heq, Finset.card_union_of_disjoint hd2]; by_cases hp1 : H.Adj t p <;> by_cases hq1 : H.Adj t q <;> simp [hp1, hq1]
              calc H.degree t = (H.neighborFinset t).card := (SimpleGraph.card_neighborFinset_eq_degree H t).symm
                _ = ((H.neighborFinset t ∩ B) ∪ (H.neighborFinset t ∩ {p, q})).card := congrArg Finset.card hpart
                _ = (H.neighborFinset t ∩ B).card + (H.neighborFinset t ∩ {p, q}).card := Finset.card_union_of_disjoint hd
                _ = (H.neighborFinset t ∩ B).card + (if H.Adj t p then 1 else 0) + (if H.Adj t q then 1 else 0) := by rw [hpair]; omega
            rw [Finset.sum_congr rfl h1', Finset.sum_add_distrib, Finset.sum_add_distrib]
            have hhs : ∑ t ∈ B, (H.neighborFinset t ∩ B).card = 2 * (edgesIn H B).card := by
              have heq := (H.induce (B : Set S)).sum_degrees_eq_twice_card_edges
              rw [card_edgeFinset_induce_eq_card_edgesIn] at heq; rw [← heq]
              refine Finset.sum_bij (fun t ht => (⟨t, ht⟩ : B)) (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => congrArg Subtype.val h) (fun x _ => ⟨x.val, x.property, rfl⟩) fun t ht => ?_
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have : ((H.induce (B : Set S)).neighborFinset ⟨t, ht⟩).image Subtype.val = H.neighborFinset t ∩ B := by
                ext z; simp only [Finset.mem_image, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
                exact ⟨fun ⟨r, hr, hval⟩ => ⟨hval ▸ hr, hval ▸ r.property⟩, fun ⟨h1, h2⟩ => ⟨⟨z, h2⟩, h1, rfl⟩⟩
              rw [← this, Finset.card_image_of_injective _ Subtype.val_injective]
            rw [hhs, Finset.sum_boole, Finset.sum_boole]; change 2 * (edgesIn H B).card + (B.filter (fun t => H.Adj t p)).card + (B.filter (fun t => H.Adj t q)).card = 2 * (edgesIn H B).card + kB; dsimp only [kB]; omega
          rw [hH_sum, hcs_f, Nat.cast_one]
        have hex_d3_B : ∃ y ∈ B, G.degree y.val = 3 := by
          by_contra hno4; push Not at hno4
          have hge4 : 4 * B.card ≤ ∑ t ∈ B, G.degree t.val := by
            calc 4 * B.card = ∑ _t ∈ B, 4 := by simp [mul_comm]
              _ ≤ ∑ t ∈ B, G.degree t.val := Finset.sum_le_sum fun t ht => by
                have := three_le_degree_of_isThreeConnected h3 t.val; have := hno4 t ht; omega
          by_cases had : H.Adj p q
          · rw [ite_eq_left had] at hse he_B_split; omega
          · rw [ite_eq_right had] at hse he_B_split; omega
        rcases hex_d3_B with ⟨y, hyB, hyd3⟩
        exact absurd ((hlift_from_H_2 (X \ {v2s, bs})
          (fun t ht => by have := (Finset.mem_sdiff.1 ht).2; simp at this; exact ⟨fun h => this.1 (Subtype.ext h), fun h => this.2 (Subtype.ext h)⟩) h2X).2
          y.val ((mem_goodSet G _).2 (hall_d3 _ hyd3)) (Finset.mem_erase.1 y.property).1 (fun h => hvB ((show y = v2s from Subtype.ext h) ▸ hyB))
          (fun t ht heq => by
            have htX := (Finset.mem_sdiff.1 ht).1
            have : t = y := Subtype.ext heq.symm; subst this
            rcases Finset.mem_union.1 htX with hA | hpq'
            · exact Finset.disjoint_left.1 hAB hA hyB
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hpq'
              rcases hpq' with rfl | rfl <;> [exact hpB hyB; exact hqB hyB])) (by omega)
      -- Case 4: `e(H[X]) < 2|X| - 2` ⇒ `s_pq = 0`, `e(X^+) = 2|X| - 2`, `e(Y^+) = 2|Y| - 2`!
      have hns_pq : ¬ H.Adj p q := by by_contra h; rw [ite_eq_left h] at hse; omega
      rw [ite_eq_right hns_pq] at hse
      obtain ⟨rX, hrXp, hrXs⟩ := hasPathIn_side_of_isTwoConnected h2H hpq ⟨a0, ha0⟩ ⟨b0, hb0⟩ hAB hpA hqA hpB hqB hun hno
      obtain ⟨rY, hrYp, hrYs⟩ := hasPathIn_side_of_isTwoConnected h2H hpq ⟨b0, hb0⟩ ⟨a0, ha0⟩ hAB.symm hpB hqB hpA hqA (by rw [Finset.union_comm]; exact hun) (fun a ha b hb hab => hno b hb a ha hab.symm)
      have hpX : p ∈ X := Finset.mem_union_right _ (by simp)
      have hqX : q ∈ X := Finset.mem_union_right _ (by simp)
      have hpY : p ∈ Y := Finset.mem_union_right _ (by simp)
      have hqY : q ∈ Y := Finset.mem_union_right _ (by simp)
      let Xplus : SimpleGraph (X : Set S) := addEdge (H.induce (X : Set S)) ⟨p, hpX⟩ ⟨q, hqX⟩
      let Yplus : SimpleGraph (Y : Set S) := addEdge (H.induce (Y : Set S)) ⟨p, hpY⟩ ⟨q, hqY⟩
      have hXe_p : Xplus.edgeFinset.card = 2 * X.card - 2 := by
        have h1 := card_edgeSet_ncard_addEdge (H.induce (X : Set S)) (a := ⟨p, hpX⟩) (b := ⟨q, hqX⟩) (fun h => hpq (congrArg Subtype.val h)) hns_pq
        rw [← ncard_edgeSet_eq_card_edgeFinset, h1, ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_induce_eq_card_edgesIn]; omega
      have hYe_p : Yplus.edgeFinset.card = 2 * Y.card - 2 := by
        have h1 := card_edgeSet_ncard_addEdge (H.induce (Y : Set S)) (a := ⟨p, hpY⟩) (b := ⟨q, hqY⟩) (fun h => hpq (congrArg Subtype.val h)) hns_pq
        rw [← ncard_edgeSet_eq_card_edgeFinset, h1, ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_induce_eq_card_edgesIn]; omega
      -- Lift `2` good vertices from `Yplus \ {p, q}` to `goodSet G ∩ B`!
      have h4Y := ih.1.1 (Y : Set S) Yplus (by rw [hY_ft]; omega) (by rw [hY_ft]; exact hY4) (by rw [hY_ft, hYe_p])
      have h2B_H : 2 ≤ (goodSet H ∩ B).card := by
        have hY_sd : Y \ {p, q} = B := by
          ext z; simp only [Y, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun hB => ⟨Or.inl hB, by rintro (rfl | rfl) <;> contradiction⟩⟩
        have hle := card_good_addEdge_diff_le hpY hqY hpq rX hrXp (fun t ht hY => by
          have := hXY_int ▸ Finset.mem_inter.2 ⟨hrXs t ht, hY⟩; simpa using this)
        rw [hY_sd] at hle
        exact (by omega : 2 ≤ (goodSet Yplus).card - 2).trans hle
      -- Lift `goodSet H ∩ B` into `goodSet G ∩ B.image Subtype.val` (since `rX` avoids `B`, replace `v₂b` inside `rX`!).
      have hrX_G : ∃ rG : G.Walk p.val q.val, rG.IsPath ∧ ∀ t ∈ rG.support, t ∈ Y.image Subtype.val → t = p.val ∨ t = q.val := by
        -- Build `rG` from `rX` in `G`: if `v₂b` is used, splice `v₂ - v₁ - b`!
        let v2b_e : Sym2 S := s(v2s, bs)
        have lift_H : ∀ {x₀ y₀ : S} (w : H.Walk x₀ y₀), v2b_e ∉ w.edges →
            ∃ q' : G.Walk x₀.val y₀.val, q'.support = w.support.map Subtype.val ∧ (w.IsPath → q'.IsPath) := by
          intro x₀ y₀ w hw; induction w with
          | nil => exact ⟨.nil, rfl, fun _ => Walk.IsPath.nil⟩
          | @cons x₀ x₁ x₂ h01 rest ihr =>
            have hne : s(x₀, x₁) ≠ v2b_e := fun h => hw (by simp [h])
            have hG01 : G.Adj x₀.val x₁.val := by
              rw [addEdge_adj] at h01; rcases h01 with h | ⟨h, _⟩; · exact h
              · exfalso; apply hne; rw [Sym2.eq_iff]; exact h
            obtain ⟨q', hqs, hqp⟩ := ihr (fun hm => hw (by simp [hm]))
            refine ⟨.cons hG01 q', by simp [hqs], fun hp => ?_⟩
            rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hp ⊢
            refine ⟨?_, (hqp ((Walk.isPath_def _).2 hp.2)).support_nodup⟩
            rw [hqs, List.mem_map]; rintro ⟨z, hz, heq⟩; exact hp.1 (Subtype.ext heq ▸ hz)
        by_cases huse : v2b_e ∈ rX.edges
        · -- Split `rX` at `v2b_e`: `p → x₀` and `y₀ → q`, splice `x₀ - v₁ - y₀`!
          have hex : ∀ {x₀ y₀ : S} (w : H.Walk x₀ y₀), w.IsPath → v2b_e ∈ w.edges →
              ∃ (a' b' : S) (w₁ : H.Walk x₀ a') (w₂ : H.Walk b' y₀),
                s(a', b') = v2b_e ∧ w₁.IsPath ∧ w₂.IsPath ∧ v2b_e ∉ w₁.edges ∧ v2b_e ∉ w₂.edges ∧
                (∀ z ∈ w₁.support, z ∈ w.support) ∧ (∀ z ∈ w₂.support, z ∈ w.support) ∧
                (∀ z ∈ w₁.support, z ∉ w₂.support) := by
            intro x₀ y₀ w; induction w with
            | nil => intro _ hm; simp at hm
            | @cons x₀ x₁ x₂ h01 rest ihr =>
              intro hp hm; rw [Walk.edges_cons, List.mem_cons] at hm
              rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hp
              rcases hm with heq | hrest
              · refine ⟨x₀, x₁, .nil, rest, heq.symm, Walk.IsPath.nil, (Walk.isPath_def _).2 hp.2, by simp,
                  fun h => hp.1 (Walk.fst_mem_support_of_mem_edges rest (heq.symm ▸ h)),
                  fun z hz => by simp at hz; simp [hz], fun z hz => by simp [hz], fun z hz => by simp at hz; subst hz; exact hp.1⟩
              · obtain ⟨a', b', w₁, w₂, heq, hw₁p, hw₂p, h1n, h2n, h1s, h2s, hdisj⟩ := ihr ((Walk.isPath_def _).2 hp.2) hrest
                refine ⟨a', b', .cons h01 w₁, w₂, heq,
                  by rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]; exact ⟨fun h => hp.1 (h1s x₀ h), hw₁p.support_nodup⟩,
                  hw₂p,
                  by rw [Walk.edges_cons, List.mem_cons]; rintro (h | h)
                     · exact hp.1 (Walk.fst_mem_support_of_mem_edges rest (h ▸ hrest))
                     · exact h1n h,
                  h2n,
                  fun z hz => by
                    simp only [Walk.support_cons, List.mem_cons] at hz ⊢
                    rcases hz with rfl | hz
                    · exact Or.inl rfl
                    · exact Or.inr (h1s z hz),
                  fun z hz => by simp [h2s z hz],
                  fun z hz1 hz2 => by
                    simp only [Walk.support_cons, List.mem_cons] at hz1
                    rcases hz1 with rfl | hz1
                    · exact hp.1 (h2s z hz2)
                    · exact hdisj z hz1 hz2⟩
          obtain ⟨a', b', w₁, w₂, heq, hw₁p, hw₂p, h1n, h2n, h1s, h2s, hdisj⟩ := hex rX hrXp huse
          obtain ⟨q₁, hq1s, hq1p⟩ := lift_H w₁ h1n
          obtain ⟨q₂, hq2s, hq2p⟩ := lift_H w₂ h2n
          have ha1 : G.Adj a'.val v₁ := by
            rw [Sym2.eq_iff] at heq; rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact hadj12.symm; exact h1b_adj.symm]
          have h1b : G.Adj v₁ b'.val := by
            rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact h1b_adj; exact hadj12]
          let mid : G.Walk a'.val q.val := .cons ha1 (.cons h1b q₂)
          have hmid_p : mid.IsPath := by
            rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
            refine ⟨?_, ?_, (hq2p hw₂p).support_nodup⟩
            · simp only [List.mem_cons, not_or, hq2s, List.mem_map]
              exact ⟨(Finset.mem_erase.1 a'.property).1, fun ⟨z, hz, hv⟩ => hdisj a' (Walk.end_mem_support w₁) (Subtype.ext hv ▸ hz)⟩
            · rw [hq2s, List.mem_map]; rintro ⟨z, _, hv⟩; exact (Finset.mem_erase.1 z.property).1 hv
          refine ⟨q₁.append mid, isPath_append_of_inter (hq1p hw₁p) hmid_p fun z hz1 hz2 => by
            rw [hq1s, List.mem_map] at hz1; rcases hz1 with ⟨t1, ht1, rfl⟩
            simp only [mid, Walk.support_cons, List.mem_cons, hq2s, List.mem_map] at hz2
            rcases hz2 with h | h | ⟨t2, ht2, hv⟩
            · exact h
            · exact ((Finset.mem_erase.1 t1.property).1 h).elim
            · exact (hdisj t1 ht1 (Subtype.ext hv ▸ ht2)).elim,
            fun z hz hY => by
              have hzt : z = v₁ ∨ ∃ t ∈ rX.support, t.val = z := by
                rcases (mem_support_append_iff q₁ mid z).1 hz with h1 | h2
                · rw [hq1s, List.mem_map] at h1; rcases h1 with ⟨t, ht, rfl⟩; exact Or.inr ⟨t, h1s t ht, rfl⟩
                · simp only [mid, Walk.support_cons, List.mem_cons, hq2s, List.mem_map] at h2
                  rcases h2 with rfl | rfl | ⟨t, ht, rfl⟩
                  · exact Or.inr ⟨a', h1s a' (Walk.end_mem_support w₁), rfl⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨t, h2s t ht, rfl⟩
              rcases Finset.mem_image.1 hY with ⟨tY, htY, rfl⟩
              rcases hzt with h | ⟨t, ht, hv⟩
              · exact ((Finset.mem_erase.1 tY.property).1 h).elim
              · have := hXY_int ▸ Finset.mem_inter.2 ⟨hrXs t ht, Subtype.ext hv ▸ htY⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h1 | h2 <;> [exact Or.inl (hv.symm.trans (congrArg Subtype.val h1)); exact Or.inr (hv.symm.trans (congrArg Subtype.val h2))]⟩
        · obtain ⟨qG, hqs, hqp⟩ := lift_H rX huse
          refine ⟨qG, hqp hrXp, fun z hz hY => by
            rw [hqs, List.mem_map] at hz; rcases hz with ⟨t, ht, rfl⟩
            rcases Finset.mem_image.1 hY with ⟨tY, htY, hv⟩
            have := hXY_int ▸ Finset.mem_inter.2 ⟨hrXs t ht, Subtype.ext hv ▸ htY⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h1 | h2 <;> [exact Or.inl (congrArg Subtype.val h1); exact Or.inr (congrArg Subtype.val h2)]⟩
      obtain ⟨rG, hrGp, hrGi⟩ := hrX_G
      have h2B_G : 2 ≤ (goodSet G ∩ B.image Subtype.val).card := by
        let f : (Y : Set S) ↪ V := ⟨fun t => t.val.val, fun t1 t2 h => Subtype.ext (Subtype.ext h)⟩
        have hsd : (goodSet Yplus).card - 2 ≤ (goodSet Yplus \ ({⟨p, hpY⟩, ⟨q, hqY⟩} : Finset (Y : Set S))).card := by
          have h1 := Finset.card_sdiff_add_card_inter (goodSet Yplus) ({⟨p, hpY⟩, ⟨q, hqY⟩} : Finset (Y : Set S))
          have h2 : (goodSet Yplus ∩ {⟨p, hpY⟩, ⟨q, hqY⟩}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
          omega
        have hsubG : (goodSet Yplus \ ({⟨p, hpY⟩, ⟨q, hqY⟩} : Finset (Y : Set S))).image f ⊆ goodSet G ∩ B.image Subtype.val := by
          intro z hz; rcases Finset.mem_image.1 hz with ⟨t, ht, rfl⟩
          rcases Finset.mem_sdiff.1 ht with ⟨htG, htn⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htn
          have htp : t.val ≠ p := fun h => htn.1 (Subtype.ext h)
          have htq : t.val ≠ q := fun h => htn.2 (Subtype.ext h)
          have htB : t.val ∈ B := (Finset.mem_union.1 t.property).resolve_right (by simp [htp, htq])
          have hsub_f : ∀ a b : (Y : Set S), Yplus.Adj a b → s(a, b) ≠ s(⟨p, hpY⟩, ⟨q, hqY⟩) → G.Adj (f a) (f b) := by
            intro a b hab hne; rw [addEdge_adj] at hab
            rcases hab with h | ⟨h, _⟩
            · rw [SimpleGraph.induce_adj, addEdge_adj] at h
              rcases h with hg | ⟨hvb, _⟩
              · exact hg
              · exfalso; rcases hvb with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hno_vb_pq ⟨(Finset.mem_union.1 a.property).resolve_left (fun hB => hvB (h1 ▸ hB)) |> fun hp' => h1 ▸ hp',
                    (Finset.mem_union.1 b.property).resolve_left (fun hB => hbB (h2 ▸ hB)) |> fun hp' => h2 ▸ hp'⟩
                · exact hno_vb_pq ⟨(Finset.mem_union.1 b.property).resolve_left (fun hB => hvB (h2 ▸ hB)) |> fun hp' => h2 ▸ hp',
                    (Finset.mem_union.1 a.property).resolve_left (fun hB => hbB (h1 ▸ hB)) |> fun hp' => h1 ▸ hp'⟩
            · exfalso; apply hne; rw [Sym2.eq_iff]; exact h
          exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 (isGoodVertex_replace_edge f hsub_f (fun h => hpq (congrArg Subtype.val h))
            ((mem_goodSet Yplus t).1 htG) htn.1 htn.2 rG hrGp fun w hw a hwa => by
              rcases hrGi w hw (hwa ▸ Finset.mem_image.2 ⟨a.val, a.property, rfl⟩) with h1 | h2
              · exact Or.inl (Subtype.ext (Subtype.ext (hwa.symm.trans h1)))
              · exact Or.inr (Subtype.ext (Subtype.ext (hwa.symm.trans h2)))),
            Finset.mem_image.2 ⟨t.val, htB, rfl⟩⟩
        calc 2 ≤ (goodSet Yplus).card - 2 := by omega
          _ ≤ (goodSet Yplus \ ({⟨p, hpY⟩, ⟨q, hqY⟩} : Finset (Y : Set S))).card := hsd
          _ = ((goodSet Yplus \ ({⟨p, hpY⟩, ⟨q, hqY⟩} : Finset (Y : Set S))).image f).card := (Finset.card_image_of_injective _ f.injective).symm
          _ ≤ (goodSet G ∩ B.image Subtype.val).card := Finset.card_le_card hsubG
      have h4_plus_1 : ∀ (y : V), y ∈ goodSet G → y ≠ v₁ → y ≠ v₂ → y ∉ B.image Subtype.val → False := by
        intro y hy hy1 hy2 hyB
        have hd : Disjoint (goodSet G ∩ B.image Subtype.val) ({v₁, v₂, y} : Finset V) :=
          Finset.disjoint_left.2 fun t ht1 ht2 => by
            rcases Finset.mem_image.1 (Finset.mem_inter.1 ht1).2 with ⟨s, hs, rfl⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
            rcases ht2 with h | h | h
            · exact (Finset.mem_erase.1 s.property).1 h
            · exact hvB ((show s = v2s from Subtype.ext h) ▸ hs)
            · exact hyB (h ▸ Finset.mem_image.2 ⟨s, hs, rfl⟩)
        have h3sub : ({v₁, v₂, y} : Finset V) ⊆ goodSet G := fun t ht => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl <;>
            [exact (mem_goodSet G _).2 (hall_d3 _ hv1_d); exact (mem_goodSet G _).2 (hall_d3 _ hv2_d); exact hy]
        have hc3 : ({v₁, v₂, y} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hv12, hy1.symm]), Finset.card_pair hy2.symm]
        have hle := Finset.card_le_card (Finset.union_subset (Finset.inter_subset_left : goodSet G ∩ B.image Subtype.val ⊆ goodSet G) h3sub)
        rw [Finset.card_union_of_disjoint hd, hc3] at hle; omega
      -- If `G.degree b = 3`, `b ∈ goodSet G` gives `4 + 1 = 5`!
      by_cases hbd3 : G.degree b = 3
      · exact h4_plus_1 b ((mem_goodSet G b).2 (hall_d3 b hbd3)) hv1b.symm hvb.symm
          (fun hm => by rcases Finset.mem_image.1 hm with ⟨s, hs, hv⟩; exact hbB ((show s = bs from Subtype.ext hv) ▸ hs))
      -- Else `4 ≤ G.degree b`! Find a vertex `t ∈ goodSet Xplus \ {p, q, v₂, b}` and lift it to `goodSet G \ (B ∪ {v₁, v₂})`!
      have hbd4 : 4 ≤ G.degree b := by have := three_le_degree_of_isThreeConnected h3 b; omega
      have h4X := ih.1.1 (X : Set S) Xplus (by rw [hX_ft]; omega) (by rw [hX_ft]; exact hX4) (by rw [hX_ft, hXe_p])
      have hlift_X : ∀ (t : (X : Set S)), t ∈ goodSet Xplus →
          t.val ≠ p → t.val ≠ q → t.val ≠ v2s → t.val ≠ bs → False := by
        intro t ht htp htq htv htb
        have htA : t.val ∈ A := (Finset.mem_union.1 t.property).resolve_right (by simp [htp, htq])
        have htH : t.val ∈ goodSet H := good_addEdge_diff_subset hpX hqX hpq rY hrYp
          (fun w hw hX => by have := hXY_int ▸ Finset.mem_inter.2 ⟨hX, hrYs w hw⟩; simpa using this) t ht htp htq
        have htG : t.val.val ∈ goodSet G := by
          let f : (S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          exact (mem_goodSet G _).2 (isGoodVertex_replace_edge f
            (fun a₁ b₁ h1 hne => by
              rw [addEdge_adj] at h1
              rcases h1 with h | ⟨h, _⟩
              · exact h
              · exfalso; exact hne (Sym2.eq_iff.2 h))
            hv2bs ((mem_goodSet H _).1 htH) htv htb r_v2b hr_v2bp
            (fun w hw a hwa => by
              rcases hr_v2bi w hw (hwa ▸ a.property) with h1 | h2
              · exact Or.inl (Subtype.ext (hwa.symm.trans h1))
              · exact Or.inr (Subtype.ext (hwa.symm.trans h2))))
        exact h4_plus_1 t.val.val htG (Finset.mem_erase.1 t.val.property).1 (fun h => htv (Subtype.ext h))
          (fun hm => by rcases Finset.mem_image.1 hm with ⟨s, hs, hv⟩; exact Finset.disjoint_left.1 hAB htA (Subtype.ext hv ▸ hs))
      -- If `|{p, q, v2s, bs}| ≤ 3`, pigeonhole on `h4X` immediately produces `t`!
      by_cases hnot4 : ¬ (p ≠ v2s ∧ p ≠ bs ∧ q ≠ v2s ∧ q ≠ bs)
      · have hle3 : (({⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩, ⟨bs, hbX⟩} : Finset (X : Set S))).card ≤ 3 := by
          push Not at hnot4
          by_cases h1 : p = v2s
          · have heq : ({⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩, ⟨bs, hbX⟩} : Finset (X : Set S)) = {⟨p, hpX⟩, ⟨q, hqX⟩, ⟨bs, hbX⟩} := by
              have hpe : (⟨v2s, hv2X⟩ : X) = ⟨p, hpX⟩ := Subtype.ext h1.symm
              ext z; simp only [hpe, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
            rw [heq]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          by_cases h2 : p = bs
          · have heq : ({⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩, ⟨bs, hbX⟩} : Finset (X : Set S)) = {⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩} := by
              have hpe : (⟨bs, hbX⟩ : X) = ⟨p, hpX⟩ := Subtype.ext h2.symm
              ext z; simp only [hpe, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
            rw [heq]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          by_cases h3' : q = v2s
          · have heq : ({⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩, ⟨bs, hbX⟩} : Finset (X : Set S)) = {⟨p, hpX⟩, ⟨q, hqX⟩, ⟨bs, hbX⟩} := by
              have hqe : (⟨v2s, hv2X⟩ : X) = ⟨q, hqX⟩ := Subtype.ext h3'.symm
              ext z; simp only [hqe, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
            rw [heq]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          have h4 := hnot4 h1 h2 h3'
          have heq : ({⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩, ⟨bs, hbX⟩} : Finset (X : Set S)) = {⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩} := by
            have hqe : (⟨bs, hbX⟩ : X) = ⟨q, hqX⟩ := Subtype.ext h4.symm
            ext z; simp only [hqe, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
          rw [heq]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        have hpos : (goodSet Xplus \ {⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩, ⟨bs, hbX⟩}).Nonempty := by
          have hsd := Finset.card_sdiff_add_card_inter (goodSet Xplus) ({⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩, ⟨bs, hbX⟩} : Finset (X : Set S))
          have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := goodSet Xplus) (s₂ := ({⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩, ⟨bs, hbX⟩} : Finset (X : Set S))))
          exact Finset.card_pos.1 (by omega)
        rcases hpos with ⟨t, ht⟩
        rcases Finset.mem_sdiff.1 ht with ⟨htG, htn⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htn
        exact hlift_X t htG (fun h => htn.1 (Subtype.ext h)) (fun h => htn.2.1 (Subtype.ext h))
          (fun h => htn.2.2.1 (Subtype.ext h)) (fun h => htn.2.2.2 (Subtype.ext h))
      -- Otherwise `p, q, v2s, bs` are 4 distinct vertices: apply `not_subset_four_of_pair_edges` to `Xplus`!
      push Not at hnot4; obtain ⟨hpv, hpb, hqv, hqb⟩ := hnot4
      have hv2A : v2s ∈ A := (Finset.mem_union.1 hv2X).resolve_right (by simp [hpv.symm, hqv.symm])
      have hbA : bs ∈ A := (Finset.mem_union.1 hbX).resolve_right (by simp [hpb.symm, hqb.symm])
      have hdeg_Xp : ∀ (a : X), a.val ∈ A → Xplus.degree a = H.degree a.val := by
        intro a ha; rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        have : (Xplus.neighborFinset a).image Subtype.val = H.neighborFinset a.val := by
          ext z; simp only [Finset.mem_image, SimpleGraph.mem_neighborFinset]
          constructor
          · rintro ⟨r, hra, rfl⟩; rw [addEdge_adj] at hra
            rcases hra with h | ⟨h, _⟩; · exact h
            · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact (hpA (mem_of_eq_mem (congrArg Subtype.val h1 : a.val = p).symm ha)).elim
              · exact (hqA (mem_of_eq_mem (congrArg Subtype.val h1 : a.val = q).symm ha)).elim
          · intro haz
            have hzX : z ∈ X := by
              by_cases h1 : z = p; · exact Finset.mem_union_right _ (by simp [h1])
              by_cases h2 : z = q; · exact Finset.mem_union_right _ (by simp [h2])
              exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ z⟩⟩)).resolve_right fun hB => hno a.val ha z hB haz)
            exact ⟨⟨z, hzX⟩, addEdge_adj.2 (Or.inl haz), rfl⟩
        rw [← this, Finset.card_image_of_injective _ Subtype.val_injective]
      have hX5 : 5 ≤ X.card := by
        by_contra hlt5; have hX4e : X.card = 4 := by omega
        have := hdeg_Xp ⟨bs, hbX⟩ hbA; rw [(hdeg_H bs).2.1 rfl] at this
        have hle3 : Xplus.degree ⟨bs, hbX⟩ ≤ 3 := by
          have hs : Xplus.neighborFinset ⟨bs, hbX⟩ ⊆ Finset.univ.erase ⟨bs, hbX⟩ := fun z hz =>
            Finset.mem_erase.2 ⟨(Xplus.ne_of_adj ((SimpleGraph.mem_neighborFinset Xplus _ z).1 hz)).symm, Finset.mem_univ z⟩
          calc Xplus.degree ⟨bs, hbX⟩ = (Xplus.neighborFinset ⟨bs, hbX⟩).card := (SimpleGraph.card_neighborFinset_eq_degree _ _).symm
            _ ≤ (Finset.univ.erase ⟨bs, hbX⟩).card := Finset.card_le_card hs
            _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hX_ft, hX4e]
        omega
      obtain ⟨t, htG, htn⟩ := not_subset_four_of_pair_edges ih X.card (by omega) (X : Set S) Xplus hX_ft hX5 hXe_p
        ⟨p, hpX⟩ ⟨q, hqX⟩ ⟨v2s, hv2X⟩ ⟨bs, hbX⟩
        (fun h => hpq (congrArg Subtype.val h)) (fun h => hpv (congrArg Subtype.val h))
        (fun h => hpb (congrArg Subtype.val h)) (fun h => hqv (congrArg Subtype.val h))
        (fun h => hqb (congrArg Subtype.val h)) (fun h => hv2bs (congrArg Subtype.val h))
        (addEdge_adj.2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, fun h => hpq (congrArg Subtype.val h)⟩))
        (addEdge_adj.2 (Or.inl (addEdge_adj.2 (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hv2bs⟩))))
        (fun a ha1 ha2 => by
          have haA : a.val ∈ A := (Finset.mem_union.1 a.property).resolve_right (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => ha1 (Subtype.ext h), fun h => ha2 (Subtype.ext h)⟩)
          rw [hdeg_Xp a haA]; exact hdeg3_H a.val)
        (by rw [hdeg_Xp ⟨v2s, hv2X⟩ hv2A, (hdeg_H v2s).1 rfl, hv2_d])
        (by rw [hdeg_Xp ⟨bs, hbX⟩ hbA, (hdeg_H bs).2.1 rfl]; exact hbd4)
        (by
          intro u' w' E1 E2 huw' hE1ne hE2ne hE12 huE1 hwE1 huE2 hwE2 hunE hnoE
          have hside_ok : ∀ (E E' : Finset X), E.Nonempty → E'.Nonempty → Disjoint E E' →
              u' ∉ E → w' ∉ E → u' ∉ E' → w' ∉ E' →
              E ∪ E' = (Finset.univ.erase u').erase w' → (∀ a ∈ E, ∀ b ∈ E', ¬ Xplus.Adj a b) →
              (E ∩ ({⟨p, hpX⟩, ⟨q, hqX⟩, ⟨v2s, hv2X⟩, ⟨bs, hbX⟩} : Finset X)).Nonempty := by
            intro E E' ⟨e0, he0⟩ ⟨e'0, he'0⟩ hEE' huE hwE huE' hwE' hunE' hnoE'
            by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hE_not4 : ∀ z ∈ E, z.val ≠ p ∧ z.val ≠ q ∧ z.val ≠ v2s ∧ z.val ≠ bs := fun z hz => by
              refine ⟨?_, ?_, ?_, ?_⟩
              · intro h; exact Finset.notMem_empty z (hempty ▸ Finset.mem_inter.2 ⟨hz, by simp [show z = ⟨p, hpX⟩ from Subtype.ext h]⟩)
              · intro h; exact Finset.notMem_empty z (hempty ▸ Finset.mem_inter.2 ⟨hz, by simp [show z = ⟨q, hqX⟩ from Subtype.ext h]⟩)
              · intro h; exact Finset.notMem_empty z (hempty ▸ Finset.mem_inter.2 ⟨hz, by simp [show z = ⟨v2s, hv2X⟩ from Subtype.ext h]⟩)
              · intro h; exact Finset.notMem_empty z (hempty ▸ Finset.mem_inter.2 ⟨hz, by simp [show z = ⟨bs, hbX⟩ from Subtype.ext h]⟩)
            obtain ⟨pw, _, hpw⟩ := (h3.2 u'.val.val w'.val.val).2 e0.val.val
              (by simp [show e0.val.val ≠ u'.val.val from fun h => huE (Subtype.ext (Subtype.ext h) ▸ he0),
                        show e0.val.val ≠ w'.val.val from fun h => hwE (Subtype.ext (Subtype.ext h) ▸ he0)])
              e'0.val.val
              (by simp [show e'0.val.val ≠ u'.val.val from fun h => huE' (Subtype.ext (Subtype.ext h) ▸ he'0),
                        show e'0.val.val ≠ w'.val.val from fun h => hwE' (Subtype.ext (Subtype.ext h) ▸ he'0)])
            have hstay : ∀ {s r : V} (w : G.Walk s r), s ∈ E.image (fun t : X => t.val.val) →
                (∀ z ∈ w.support, z ≠ u'.val.val ∧ z ≠ w'.val.val) → r ∈ E.image (fun t : X => t.val.val) := by
              intro s r w hs hw; induction w with
              | nil => exact hs
              | @cons s m r hsm rest ihw =>
                rcases Finset.mem_image.1 hs with ⟨a, ha, rfl⟩
                have ha4 := hE_not4 a ha
                have haA : a.val ∈ A := (Finset.mem_union.1 a.property).resolve_right (by simp [ha4.1, ha4.2.1])
                have hm1 : m ≠ v₁ := fun h => by
                  have := hv1_nb ▸ (SimpleGraph.mem_neighborFinset G v₁ a.val.val).2 (h ▸ hsm.symm)
                  simp only [Finset.mem_insert, Finset.mem_singleton] at this
                  rcases this with h' | h' | h'
                  · exact ha4.2.2.1 (Subtype.ext h')
                  · exact ha4.2.2.2 (Subtype.ext h')
                  · exact Finset.disjoint_left.1 hAB haA ((show a.val = cs from Subtype.ext h').symm ▸ hcB)
                have hmS : m ∈ S := Finset.mem_erase.2 ⟨hm1, Finset.mem_univ _⟩
                have hmX : (⟨m, hmS⟩ : S) ∈ X := by
                  by_cases h1 : (⟨m, hmS⟩ : S) = p; · exact Finset.mem_union_right _ (by simp [h1])
                  by_cases h2 : (⟨m, hmS⟩ : S) = q; · exact Finset.mem_union_right _ (by simp [h2])
                  exact Finset.mem_union_left _ ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ _⟩⟩)).resolve_right
                    fun hB => hno a.val haA ⟨m, hmS⟩ hB (addEdge_adj.2 (Or.inl hsm)))
                have hm_uw := hw m (by simp)
                have hmE : (⟨⟨m, hmS⟩, hmX⟩ : X) ∈ E :=
                  (Finset.mem_union.1 (hunE' ▸ Finset.mem_erase.2 ⟨fun h => hm_uw.2 (congrArg (fun t : X => t.val.val) h),
                    Finset.mem_erase.2 ⟨fun h => hm_uw.1 (congrArg (fun t : X => t.val.val) h), Finset.mem_univ _⟩⟩)).resolve_right
                    fun hmE' => hnoE' a ha ⟨⟨m, hmS⟩, hmX⟩ hmE' (addEdge_adj.2 (Or.inl (addEdge_adj.2 (Or.inl hsm))))
                exact ihw (Finset.mem_image.2 ⟨⟨⟨m, hmS⟩, hmX⟩, hmE, rfl⟩) fun z hz => hw z (by simp [hz])
            rcases Finset.mem_image.1 (hstay pw (Finset.mem_image.2 ⟨e0, he0, rfl⟩) fun z hz => by simpa using hpw z hz) with ⟨a, ha, hval⟩
            exact Finset.disjoint_left.1 hEE' ha (Subtype.ext (Subtype.ext hval) ▸ he'0)
          exact ⟨hside_ok E1 E2 hE1ne hE2ne hE12 huE1 hwE1 huE2 hwE2 hunE hnoE,
                 hside_ok E2 E1 hE2ne hE1ne hE12.symm huE2 hwE2 huE1 hwE1 (by rw [Finset.union_comm]; exact hunE)
                   (fun a ha b hb hab => hnoE b hb a ha hab.symm)⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at htn
      exact hlift_X t htG (fun h => htn.1 (Subtype.ext h)) (fun h => htn.2.1 (Subtype.ext h))
        (fun h => htn.2.2.1 (Subtype.ext h)) (fun h => htn.2.2.2 (Subtype.ext h))
  exact h5_of_H (by
    by_contra hge5; push Not at hge5
    have hsd := Finset.card_sdiff_add_card_inter (goodSet H) ({v2s, bs} : Finset S)
    have hle2 : (goodSet H ∩ {v2s, bs}).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    exact hlt5 (hlift_from_H (Finset.univ \ {v2s, bs})
      (fun t ht => by have := (Finset.mem_sdiff.1 ht).2; simp at this; exact ⟨fun h => this.1 (Subtype.ext h), fun h => this.2 (Subtype.ext h)⟩)
      (by
        have : goodSet H \ {v2s, bs} ⊆ goodSet H ∩ (Finset.univ \ {v2s, bs}) := fun t ht => by
          rcases Finset.mem_sdiff.1 ht with ⟨h1, h2⟩; exact Finset.mem_inter.2 ⟨h1, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h2⟩⟩
        exact (by omega : 3 ≤ (goodSet H \ {v2s, bs}).card).trans (Finset.card_le_card this))))

/-! ### Main Strong Induction and Thomassen's Theorem -/

/-- `IndHypFull n` holds for all `n : ℕ` by strong induction on `n`. -/
theorem thomassen_ind : ∀ n : ℕ, IndHypFull n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  by_cases hn5 : n ≤ 5
  · refine ⟨⟨fun W _ _ H _ hlt h4 he => ?_, fun W _ _ H _ hlt _ h5 _ => by omega,
             fun W _ _ H _ _ hlt _ h5 _ _ => by omega⟩,
            fun W _ _ H _ hlt h5 _ => by omega⟩
    have hcard : Fintype.card W = 4 := by omega
    exact card_goodSet_eq_four_of_card_eq_four H hcard (by omega)
  push Not at hn5
  -- First prove `P_dense` for `Fintype.card W < n` (only `Fintype.card W = n - 1` is new!).
  have hih_prev : IndHypFull (n - 1) := ih (n - 1) (by omega)
  have hP_dense : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < n → 5 ≤ Fintype.card W → 2 * Fintype.card W - 1 ≤ H.edgeFinset.card →
        5 ≤ (goodSet H).card := by
    intro W _ _ H _ hlt h5 he
    by_cases hlt' : Fintype.card W < n - 1
    · exact hih_prev.2 W H hlt' h5 he
    have hcard : Fintype.card W = n - 1 := by omega
    -- Reduce `e > 2|W| - 1` to `e = 2|W| - 1` by deleting edges (using `isGoodVertex_of_le`).
    suffices ∀ (k : ℕ) (G : SimpleGraph W) [DecidableRel G.Adj],
        G.edgeFinset.card = 2 * Fintype.card W - 1 + k → 5 ≤ (goodSet G).card by
      exact this (H.edgeFinset.card - (2 * Fintype.card W - 1)) H (by omega)
    intro k; induction k with
    | zero =>
      intro G _ hGe; simp only [add_zero] at hGe
      by_cases hc5 : Fintype.card W = 5
      · exact five_good_of_card_five G hc5 (by omega)
      by_cases h3G : IsThreeConnected G
      · -- `∑ deg = 4|W| - 2 < 4|W|` ⇒ `∃ z, G.degree z = 3`.
        have hex_d3 : ∃ z : W, G.degree z = 3 := by
          by_contra hno; push Not at hno
          have hge4 : 4 * Fintype.card W ≤ ∑ v : W, G.degree v := by
            calc 4 * Fintype.card W = ∑ _v : W, 4 := by simp [mul_comm]
              _ ≤ ∑ v : W, G.degree v := Finset.sum_le_sum fun v _ => by
                have := three_le_degree_of_isThreeConnected h3G v; have := hno v; omega
          have := G.sum_degrees_eq_twice_card_edges; omega
        rcases hex_d3 with ⟨z, hz_deg⟩
        by_cases hgz : IsGoodVertex G z
        · let S : Finset W := Finset.univ.erase z
          have hSc : S.card = Fintype.card W - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
          have hS_ft : Fintype.card (S : Set W) = S.card := finset_card_coe_set S
          have hSe : (G.induce (S : Set W)).edgeFinset.card + G.degree z = G.edgeFinset.card := card_edgesIn_univ_erase_eq G z
          have h4 := (hih_prev.1.1 (S : Set W) (G.induce (S : Set W)) (by rw [hS_ft]; omega) (by rw [hS_ft]; omega)
            (by rw [hS_ft]; omega)).trans card_goodSet_induce_le_inter
          have hsd := Finset.card_sdiff_add_card_inter (goodSet G) ({z} : Finset W)
          have hsub : goodSet G ∩ S ⊆ goodSet G \ {z} := fun w hw => by
            rcases Finset.mem_inter.1 hw with ⟨h1, h2⟩
            exact Finset.mem_sdiff.2 ⟨h1, by simpa using (Finset.mem_erase.1 h2).1⟩
          have hzm : (goodSet G ∩ {z}).card = 1 := by
            have : goodSet G ∩ {z} = {z} := by ext w; simp [show z ∈ goodSet G from (mem_goodSet G z).2 hgz]
            simp [this]
          have := Finset.card_le_card hsub; omega
        · exact subcase_not_good hih_prev h3G (by omega) (Or.inr hGe) hz_deg hgz
      · exact good_of_not_three_conn hih_prev (by omega) h5 h3G (Or.inr rfl) (by simpa using hGe)
    | succ k ihk =>
      intro G _ hGe
      have hne : G.edgeFinset.Nonempty := Finset.card_pos.1 (by omega)
      rcases hne with ⟨e0, he0⟩
      let G' : SimpleGraph W := G.deleteEdges {e0}
      have hG'_c : G'.edgeFinset.card = 2 * Fintype.card W - 1 + k := by
        have heq : G'.edgeFinset = G.edgeFinset.erase e0 := by
          ext e; simp [G', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, and_comm]
        rw [heq, Finset.card_erase_of_mem he0]; omega
      exact (ihk G' hG'_c).trans (Finset.card_le_card fun v hv =>
        (mem_goodSet G v).2 (isGoodVertex_of_le (SimpleGraph.deleteEdges_le {e0}) ((mem_goodSet G' v).1 hv)))
  have hD3_ge4 : ∀ {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      IsThreeConnected H → H.edgeFinset.card = 2 * Fintype.card W - 2 →
      4 ≤ (Finset.univ.filter (fun v : W => H.degree v = 3)).card := by
    intro W _ _ H _ h3H hHe
    let D3 : Finset W := Finset.univ.filter (fun v : W => H.degree v = 3)
    let R : Finset W := Finset.univ \ D3
    have hD3R : D3.card + R.card = Fintype.card W := by
      have hsd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset W) D3
      rw [Finset.univ_inter, Finset.card_univ] at hsd
      change R.card + D3.card = Fintype.card W at hsd; omega
    have hs1 : ∑ v ∈ D3, H.degree v = 3 * D3.card := by
      calc ∑ v ∈ D3, H.degree v = ∑ _v ∈ D3, 3 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2
        _ = 3 * D3.card := by simp [mul_comm]
    have hs2 : 4 * R.card ≤ ∑ v ∈ R, H.degree v := by
      calc 4 * R.card = ∑ _v ∈ R, 4 := by simp [mul_comm]
        _ ≤ ∑ v ∈ R, H.degree v := Finset.sum_le_sum fun v hv => by
          have := three_le_degree_of_isThreeConnected h3H v
          have : H.degree v ≠ 3 := fun h => (Finset.mem_sdiff.1 hv).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
          omega
    have hsum : ∑ v ∈ D3, H.degree v + ∑ v ∈ R, H.degree v = 2 * H.edgeFinset.card := by
      have hun : D3 ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [← Finset.sum_union Finset.disjoint_sdiff, hun, H.sum_degrees_eq_twice_card_edges]
    have hW4 : 4 ≤ Fintype.card W := h3H.1
    change 4 ≤ D3.card
    omega
  refine ⟨⟨?_, ?_, ?_⟩, hP_dense⟩
  · -- `P1`: `4 ≤ |W| → 2|W| - 2 ≤ e → 4 ≤ |goodSet H|`
    intro W _ _ H _ hlt h4 he
    by_cases hlt' : Fintype.card W < n - 1
    · exact hih_prev.1.1 W H hlt' h4 he
    have hcard : Fintype.card W = n - 1 := by omega
    by_cases hdense : 2 * Fintype.card W - 1 ≤ H.edgeFinset.card
    · exact (by omega : 4 ≤ 5).trans (hP_dense W H hlt (by omega) hdense)
    have hHe : H.edgeFinset.card = 2 * Fintype.card W - 2 := by omega
    by_cases h3H : IsThreeConnected H
    · by_cases hbad : ∃ z : W, H.degree z = 3 ∧ ¬ IsGoodVertex H z
      · rcases hbad with ⟨z, hz, hng⟩
        exact (by omega : 4 ≤ 5).trans (subcase_not_good hih_prev h3H (by omega) (Or.inl hHe) hz hng)
      · push Not at hbad
        exact (hD3_ge4 H h3H hHe).trans (Finset.card_le_card fun v hv =>
          (mem_goodSet H v).2 (hbad v (Finset.mem_filter.1 hv).2))
    · exact good_of_not_three_conn hih_prev (by omega) (by omega) h3H (Or.inl rfl) (by simpa using hHe)
  · -- `P1_indep`: `IsThreeConnected H → 5 ≤ |W| → e = 2|W| - 2 → 5 ≤ |goodSet H| ∨ independent`
    intro W _ _ H _ hlt h3H h5 hHe
    by_cases hlt' : Fintype.card W < n - 1
    · exact hih_prev.1.2.1 W H hlt' h3H h5 hHe
    have hcard : Fintype.card W = n - 1 := by omega
    by_cases hc5 : Fintype.card W = 5
    · exact Or.inl (by rw [card_goodSet_eq_five_of_card_eq_five H h3H hc5 (by rw [hc5] at hHe; exact hHe)])
    by_cases hbad : ∃ z : W, H.degree z = 3 ∧ ¬ IsGoodVertex H z
    · rcases hbad with ⟨z, hz, hng⟩
      exact Or.inl (subcase_not_good hih_prev h3H (by omega) (Or.inl hHe) hz hng)
    push Not at hbad
    let D3 : Finset W := Finset.univ.filter (fun v : W => H.degree v = 3)
    have hD3_sub : D3 ⊆ goodSet H := fun v hv => (mem_goodSet H v).2 (hbad v (Finset.mem_filter.1 hv).2)
    have hD3_4 : 4 ≤ D3.card := hD3_ge4 H h3H hHe
    by_cases hD3_5 : 5 ≤ D3.card
    · exact Or.inl (hD3_5.trans (Finset.card_le_card hD3_sub))
    by_cases hex_out : ∃ w ∈ goodSet H, w ∉ D3
    · rcases hex_out with ⟨w, hwG, hwn⟩
      exact Or.inl ((by rw [Finset.card_insert_of_notMem hwn]; omega : 5 ≤ (insert w D3).card).trans
        (Finset.card_le_card (Finset.insert_subset hwG hD3_sub)))
    push Not at hex_out
    have hgood_eq : goodSet H = D3 := Finset.Subset.antisymm (fun w hw => hex_out w hw) hD3_sub
    by_cases hex_adj : ∃ v₁ ∈ D3, ∃ v₂ ∈ D3, H.Adj v₁ v₂
    · rcases hex_adj with ⟨v₁, hv1, v₂, hv2, hadj⟩
      exact Or.inl (five_good_of_adj_deg3 hih_prev h3H (by omega) (by omega) hHe hbad
        (Finset.mem_filter.1 hv1).2 (Finset.mem_filter.1 hv2).2 hadj)
    · push Not at hex_adj
      exact Or.inr fun x hx y hy => hex_adj x (hgood_eq ▸ hx) y (hgood_eq ▸ hy)
  · -- `P2`: `IsThreeConnected H → 5 ≤ |W| → e = 2|W| - 2 → deg z = 3 → 1 ≤ |goodSet H \ ({z} ∪ N(z))|`
    intro W _ _ H _ z hlt h3H h5 hHe hz_deg
    by_cases hlt' : Fintype.card W < n - 1
    · exact hih_prev.1.2.2 W H z hlt' h3H h5 hHe hz_deg
    have hcard : Fintype.card W = n - 1 := by omega
    obtain ⟨a, b, c, hab, hac, hbc, hza, hzb, hzc, hz_n⟩ := three_neighbors_of_degree_eq_three hz_deg
    have h4_nb : ({z} ∪ H.neighborFinset z).card = 4 := by
      rw [hz_n, Finset.singleton_union, Finset.card_insert_of_notMem (by simp [hza, hzb, hzc]),
        Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have h1_of_5 : 5 ≤ (goodSet H).card → 1 ≤ (goodSet H \ ({z} ∪ H.neighborFinset z)).card := fun h5G => by
      have hsd := Finset.card_sdiff_add_card_inter (goodSet H) ({z} ∪ H.neighborFinset z)
      have hle4 : (goodSet H ∩ ({z} ∪ H.neighborFinset z)).card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_right).trans h4_nb.le
      omega
    by_cases hc5 : Fintype.card W = 5
    · exact h1_of_5 (by rw [card_goodSet_eq_five_of_card_eq_five H h3H hc5 (by rw [hc5] at hHe; exact hHe)])
    by_cases hbad : ∃ y : W, H.degree y = 3 ∧ ¬ IsGoodVertex H y
    · rcases hbad with ⟨y, hy, hng⟩
      exact h1_of_5 (subcase_not_good hih_prev h3H (by omega) (Or.inl hHe) hy hng)
    push Not at hbad
    by_cases hK3 : H.Adj a b ∧ H.Adj a c ∧ H.Adj b c
    · obtain ⟨_, y, hyR, hyd⟩ := exists_deg_eq_three_outside_K4 h3H h5 hHe hz_deg hz_n hab hac hbc hza hzb hzc hK3.1 hK3.2.1 hK3.2.2
      exact Finset.card_pos.2 ⟨y, Finset.mem_sdiff.2 ⟨(mem_goodSet H y).2 (hbad y hyd), by
        rw [hz_n]; have hm := (Finset.mem_sdiff.1 hyR).2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hm ⊢
        exact hm⟩⟩
    · -- At least one pair among `{a, b, c}` is non-adjacent; delete `z` and add that edge!
      classical
      obtain ⟨p, q, r, hpq, hpr, hqr, hzp, hzq, hzr, hnb_eq, hnadj⟩ :
          ∃ p q r : W, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ z ≠ p ∧ z ≠ q ∧ z ≠ r ∧
            H.neighborFinset z = {p, q, r} ∧ ¬ H.Adj p q := by
        by_cases h1 : ¬ H.Adj a b
        · exact ⟨a, b, c, hab, hac, hbc, hza, hzb, hzc, hz_n, h1⟩
        by_cases h2 : ¬ H.Adj a c
        · exact ⟨a, c, b, hac, hab, hbc.symm, hza, hzc, hzb, by rw [hz_n, Finset.pair_comm b c], h2⟩
        push Not at h1 h2
        exact ⟨b, c, a, hbc, hab.symm, hac.symm, hzb, hzc, hza, hz_n.trans (finset_triple_rot _ _ _),
          fun h3' => hK3 ⟨h1, h2, h3'⟩⟩
      let S : Finset W := Finset.univ.erase z
      have hSc : S.card = Fintype.card W - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
      have hS_ft : Fintype.card (S : Set W) = S.card := finset_card_coe_set S
      let p0 : S := ⟨p, Finset.mem_erase.2 ⟨hzp.symm, Finset.mem_univ _⟩⟩
      let q0 : S := ⟨q, Finset.mem_erase.2 ⟨hzq.symm, Finset.mem_univ _⟩⟩
      let r0 : S := ⟨r, Finset.mem_erase.2 ⟨hzr.symm, Finset.mem_univ _⟩⟩
      let F : SimpleGraph (S : Set W) := addEdge (H.induce (S : Set W)) p0 q0
      have hFe : F.edgeFinset.card = 2 * S.card - 2 := by
        have h1 := card_edgeSet_ncard_addEdge (H.induce (S : Set W)) (a := p0) (b := q0)
          (fun h => hpq (congrArg Subtype.val h)) hnadj
        have h2 := card_edgesIn_univ_erase_eq H z
        rw [← ncard_edgeSet_eq_card_edgeFinset, h1, ncard_edgeSet_eq_card_edgeFinset]
        change (H.induce (S : Set W)).edgeFinset.card + H.degree z = H.edgeFinset.card at h2
        omega
      have h4F := hih_prev.1.1 (S : Set W) F (by rw [hS_ft]; omega) (by rw [hS_ft]; omega) (by rw [hS_ft, hFe])
      have hpos : (goodSet F \ ({p0, q0, r0} : Finset S)).Nonempty := by
        have hsd := Finset.card_sdiff_add_card_inter (goodSet F) ({p0, q0, r0} : Finset S)
        have hle3 : (goodSet F ∩ {p0, q0, r0}).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans
            ((Finset.card_insert_le _ _).trans (by linarith [Finset.card_le_two (a := q0) (b := r0)]))
        exact Finset.card_pos.1 (by omega)
      rcases hpos with ⟨v, hv⟩
      rcases Finset.mem_sdiff.1 hv with ⟨hvG, hvn⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvn
      have hzp_a : H.Adj z p := (SimpleGraph.mem_neighborFinset H z p).1 (hnb_eq.symm ▸ by simp)
      have hzq_a : H.Adj z q := (SimpleGraph.mem_neighborFinset H z q).1 (hnb_eq.symm ▸ by simp)
      let path : H.Walk p q := .cons hzp_a.symm (.cons hzq_a .nil)
      have hpath_p : path.IsPath := by
        rw [Walk.isPath_def]; simp only [path, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
        exact ⟨⟨hzp.symm, hpq⟩, hzq, not_false⟩
      have hvH : v.val ∈ goodSet H := good_addEdge_diff_subset p0.property q0.property hpq path hpath_p
        (fun t ht hS => by
          simp only [path, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> [exact Or.inl rfl; exact ((Finset.mem_erase.1 hS).1 rfl).elim; exact Or.inr rfl])
        v hvG (fun h => hvn.1 (Subtype.ext h)) (fun h => hvn.2.1 (Subtype.ext h))
      exact Finset.card_pos.2 ⟨v.val, Finset.mem_sdiff.2 ⟨hvH, by
        rw [hnb_eq]; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.mem_erase.1 v.property).1, fun h => hvn.1 (Subtype.ext h),
               fun h => hvn.2.1 (Subtype.ext h), fun h => hvn.2.2 (Subtype.ext h)⟩⟩⟩

/-- Unconditional proof of Erdős Problem #916 (Thomassen 1974), matching `Challenge.lean`
token-for-token. -/
theorem erdos_916_proof :
    ∀ n ≥ 2, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.edgeSet.ncard = 2 * n - 2 →
        ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∃ v ∉ c.support,
          ∃ s : Finset V, s.card = 3 ∧ ∀ w ∈ s, w ∈ c.support ∧ G.Adj v w := by
  classical
  intro n hn V _ G hcard he
  have he' : G.edgeFinset.card = 2 * Fintype.card V - 2 := by
    rw [← ncard_edgeSet_eq_card_edgeFinset, he, hcard]
  have hle := twice_card_edgeFinset_le G
  have hn4 : 4 ≤ Fintype.card V := by
    by_contra hlt4
    have hc : Fintype.card V = 2 ∨ Fintype.card V = 3 := by omega
    rcases hc with hc | hc <;> rw [hc] at hle he' <;> omega
  have h4 := (thomassen_ind (Fintype.card V + 1)).1.1 V G (by omega) hn4 (by omega)
  rcases Finset.card_pos.1 (by omega : 0 < (goodSet G).card) with ⟨v, hv⟩
  obtain ⟨u, c, hc, hnv, s, hs, hsw⟩ := (mem_goodSet G v).1 hv
  exact ⟨u, c, hc, v, hnv, s, hs, hsw⟩

end Erdos916Proofs
