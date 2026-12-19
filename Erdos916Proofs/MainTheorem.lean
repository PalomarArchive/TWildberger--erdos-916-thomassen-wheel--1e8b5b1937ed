/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos916Proofs.MainProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Thomassen's Theorem (Erdős Problem #916): Subcases Type III and Type II

Completes Subcase A (`¬ IsGoodVertex G z`) for Watkins–Mesner decompositions with at least one
large side `B₁` (`3 ≤ W.B₁.card`):
- `subcase_type3`: `3 ≤ W.B₁.card` and `3 ≤ W.B₂.card`
- `subcase_type2`: `3 ≤ W.B₁.card` and `W.B₂.card = 1`
-/

@[expose] public section

open SimpleGraph

namespace Erdos916Proofs

/-! ### Shared Lifting & Cycle Helpers for Types III and II -/

lemma finset_triple_rot {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl

/-- If `S.card < n` and `2 * S.card - 1 ≤ (edgesIn G S).card`, `ih.2` gives `5 ≤ (goodSet G).card`. -/
lemma dense5_of_set {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    {S : Finset V} (hltS : S.card < n) (hS2 : 2 ≤ S.card)
    (heS : 2 * S.card - 1 ≤ (edgesIn G S).card) :
    5 ≤ (goodSet G).card := by
  have hS5 : 5 ≤ S.card := by
    by_contra hlt5
    have hb := card_edgesIn_le_choose2 G S
    have hc : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases hc with hc | hc | hc <;> (rw [hc] at hb heS; omega)
  have hS_ft : Fintype.card (S : Set V) = S.card := finset_card_coe_set S
  exact (ih.2 (S : Set V) (G.induce (S : Set V)) (by rw [hS_ft]; exact hltS)
    (by rw [hS_ft]; exact hS5)
    (by rw [card_edgeFinset_induce_eq_card_edgesIn, hS_ft]; exact heS)).trans
    (card_goodSet_induce_le_inter.trans (Finset.card_le_card Finset.inter_subset_left))

/-- If `4 ≤ S.card < n` and `2 * S.card - 2 ≤ (edgesIn G S).card`, `ih.1.1` gives
`4 ≤ (goodSet G ∩ S).card`. -/
lemma four_good_of_set {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    {S : Finset V} (hltS : S.card < n) (hS4 : 4 ≤ S.card)
    (heS : 2 * S.card - 2 ≤ (edgesIn G S).card) :
    4 ≤ (goodSet G ∩ S).card := by
  have hS_ft : Fintype.card (S : Set V) = S.card := finset_card_coe_set S
  exact (ih.1.1 (S : Set V) (G.induce (S : Set V)) (by rw [hS_ft]; exact hltS)
    (by rw [hS_ft]; exact hS4)
    (by rw [card_edgeFinset_induce_eq_card_edgesIn, hS_ft]; exact heS)).trans
    card_goodSet_induce_le_inter

/-- If `4 ≤ S.card < n`, `e(S) = 2|S| - 3`, `¬ G.Adj x y` for distinct `x, y ∈ S`, and `r : x → y`
avoids `S` internally, adding `x - y` yields at least `2` good vertices in `S \ {x, y}`. -/
lemma two_good_in_set_nonadj {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    {S : Finset V} {x y : V} (hltS : S.card < n) (hS4 : 4 ≤ S.card)
    (hxS : x ∈ S) (hyS : y ∈ S) (hxy : x ≠ y) (hnadj : ¬ G.Adj x y)
    (heS : (edgesIn G S).card = 2 * S.card - 3)
    (r : G.Walk x y) (hr : r.IsPath)
    (hr_int : ∀ t ∈ r.support, t ∈ S → t = x ∨ t = y) :
    2 ≤ (goodSet G ∩ (S \ {x, y})).card := by
  classical
  let x0 : S := ⟨x, hxS⟩
  let y0 : S := ⟨y, hyS⟩
  let H : SimpleGraph (S : Set V) := addEdge (G.induce (S : Set V)) x0 y0
  have hS_ft : Fintype.card (S : Set V) = S.card := finset_card_coe_set S
  have heH : H.edgeFinset.card = 2 * S.card - 2 := by
    have h1 := card_edgeSet_ncard_addEdge (G.induce (S : Set V)) (a := x0) (b := y0)
      (fun h => hxy (congrArg Subtype.val h)) hnadj
    rw [← ncard_edgeSet_eq_card_edgeFinset, h1, ncard_edgeSet_eq_card_edgeFinset,
        card_edgeFinset_induce_eq_card_edgesIn, heS]
    omega
  have h4 : 4 ≤ (goodSet H).card :=
    ih.1.1 (S : Set V) H (by rw [hS_ft]; exact hltS) (by rw [hS_ft]; exact hS4)
      (by rw [hS_ft, heH])
  have h2 : 2 ≤ (goodSet H \ {x0, y0}).card := by
    have hsd := Finset.card_sdiff_add_card_inter (goodSet H) ({x0, y0} : Finset S)
    have hle : (goodSet H ∩ {x0, y0}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    omega
  let embS : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (goodSet H \ {x0, y0}).image embS ⊆ goodSet G ∩ (S \ {x, y}) := by
    intro v hv; rcases Finset.mem_image.1 hv with ⟨w, hw, rfl⟩
    rcases Finset.mem_sdiff.1 hw with ⟨hwg, hwn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
    have hgv : IsGoodVertex G w.val :=
      isGoodVertex_replace_edge embS (a := x0) (b := y0) (v := w)
        (fun s t hst hne => by
          rcases addEdge_adj.1 hst with h0 | ⟨hp, _⟩
          · exact h0
          · exfalso; apply hne; rw [Sym2.eq_iff]; exact hp)
        (fun h => hxy (congrArg Subtype.val h)) ((mem_goodSet H w).1 hwg) hwn.1 hwn.2
        r hr (fun t ht s hs => by
          rcases hr_int t ht ((show t = s.val from hs) ▸ s.property) with h | h
          · exact Or.inl (Subtype.ext (hs.symm.trans h))
          · exact Or.inr (Subtype.ext (hs.symm.trans h)))
    refine Finset.mem_inter.2 ⟨(mem_goodSet G w.val).2 hgv, Finset.mem_sdiff.2 ⟨w.property, ?_⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => hwn.1 (Subtype.ext e), fun e => hwn.2 (Subtype.ext e)⟩
  calc 2 ≤ (goodSet H \ {x0, y0}).card := h2
    _ = ((goodSet H \ {x0, y0}).image embS).card := (Finset.card_image_of_injective _ embS.injective).symm
    _ ≤ (goodSet G ∩ (S \ {x, y})).card := Finset.card_le_card hsub

/-- Generic `K₃` good-vertex lemma: if `u₁` is adjacent to `u₂, u₃` (with `u₁, u₂, u₃` distinct),
and we have `q₁ : w₁ → a₁` hitting `t₁ ∈ K₁` adj to `u₁`, `r_B2 : w₁ → w₃` inside `B₂` (can be
`.nil` in Type II!), `p₃ : u₃ → w₃` in `K₃ ∪ {u₃, w₃}`, and `q₂ : u₂ → a₂` in `K₂ ∪ {u₂}`, then
`IsGoodVertex G u₁`. -/
lemma good_u1_of_K3_branches {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {z a₁ a₂ u₁ u₂ u₃ w₁ w₃ t₁ : V} {K₁ K₂ K₃ B₂ : Finset V}
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (hadj12 : G.Adj u₁ u₂) (hadj13 : G.Adj u₁ u₃) (hadj23 : G.Adj u₂ u₃)
    (ha1z : G.Adj a₁ z) (ha2z : G.Adj a₂ z)
    (h12a : a₁ ≠ a₂) (ha1K : a₁ ∈ K₁) (ha2K : a₂ ∈ K₂) (ht1K : t₁ ∈ K₁) (hu1t1 : G.Adj u₁ t₁)
    (hzK1 : z ∉ K₁) (hzK2 : z ∉ K₂) (hzK3 : z ∉ K₃)
    (hK12 : Disjoint K₁ K₂) (hK13 : Disjoint K₁ K₃) (hK23 : Disjoint K₂ K₃)
    (hK1B2 : Disjoint K₁ B₂) (hK2B2 : Disjoint K₂ B₂) (hK3B2 : Disjoint K₃ B₂)
    (hzB2 : z ∉ B₂)
    (hu1K1 : u₁ ∉ K₁) (hu1K2 : u₁ ∉ K₂) (hu1K3 : u₁ ∉ K₃) (hu1B2 : u₁ ∉ B₂) (hu1z : u₁ ≠ z)
    (hu2K1 : u₂ ∉ K₁) (hu2K2 : u₂ ∉ K₂) (hu2K3 : u₂ ∉ K₃) (hu2B2 : u₂ ∉ B₂) (hu2z : u₂ ≠ z)
    (hu3K1 : u₃ ∉ K₁) (hu3K2 : u₃ ∉ K₂) (hu3K3 : u₃ ∉ K₃) (hu3B2 : u₃ ∉ B₂) (hu3z : u₃ ≠ z)
    (hw1B2 : w₁ ∈ B₂) (hw3B2 : w₃ ∈ B₂)
    (q₁ : G.Walk w₁ a₁) (hq₁ : q₁.IsPath) (ht1q : t₁ ∈ q₁.support)
    (hq₁_in : ∀ x ∈ q₁.support, x = w₁ ∨ x ∈ K₁)
    (rB2 : G.Walk w₁ w₃) (hrB2 : rB2.IsPath) (hrB2_in : ∀ x ∈ rB2.support, x ∈ B₂)
    (p₃ : G.Walk u₃ w₃) (hp₃ : p₃.IsPath)
    (hp₃_in : ∀ x ∈ p₃.support, x = u₃ ∨ x = w₃ ∨ x ∈ K₃)
    (q₂ : G.Walk u₂ a₂) (hq₂ : q₂.IsPath) (hq₂_in : ∀ x ∈ q₂.support, x = u₂ ∨ x ∈ K₂) :
    IsGoodVertex G u₁ := by
  have hw1K1 : w₁ ∉ K₁ := fun h => Finset.disjoint_left.1 hK1B2 h hw1B2
  have hw1K2 : w₁ ∉ K₂ := fun h => Finset.disjoint_left.1 hK2B2 h hw1B2
  have hw1K3 : w₁ ∉ K₃ := fun h => Finset.disjoint_left.1 hK3B2 h hw1B2
  have hw3K1 : w₃ ∉ K₁ := fun h => Finset.disjoint_left.1 hK1B2 h hw3B2
  have hw3K2 : w₃ ∉ K₂ := fun h => Finset.disjoint_left.1 hK2B2 h hw3B2
  have hw3K3 : w₃ ∉ K₃ := fun h => Finset.disjoint_left.1 hK3B2 h hw3B2
  have hw1z : w₁ ≠ z := not_mem_of_eq_mem hzB2 hw1B2 |>.symm
  have hw3z : w₃ ≠ z := not_mem_of_eq_mem hzB2 hw3B2 |>.symm
  -- Path `s1 : a₁ → w₃` = `q₁.reverse.append rB2`
  let s1 : G.Walk a₁ w₃ := q₁.reverse.append rB2
  have hs1 : s1.IsPath := isPath_append_of_inter hq₁.reverse hrB2 fun x hx1 hx2 => by
    rw [Walk.support_reverse, List.mem_reverse] at hx1
    rcases hq₁_in x hx1 with hxw | hK1
    · exact hxw
    · exact (Finset.disjoint_left.1 hK1B2 hK1 (hrB2_in x hx2)).elim
  have hs1_in : ∀ x ∈ s1.support, x ∈ K₁ ∨ x ∈ B₂ := fun x hx => by
    rcases (mem_support_append_iff q₁.reverse rB2 x).1 hx with h1 | h2
    · rw [Walk.support_reverse, List.mem_reverse] at h1
      rcases hq₁_in x h1 with hxw | hK1
      · exact Or.inr (mem_of_eq_mem hxw hw1B2)
      · exact Or.inl hK1
    · exact Or.inr (hrB2_in x h2)
  -- Path `s2 : a₁ → u₃` = `s1.append p₃.reverse`
  let s2 : G.Walk a₁ u₃ := s1.append p₃.reverse
  have hs2 : s2.IsPath := isPath_append_of_inter hs1 hp₃.reverse fun x hx1 hx2 => by
    rw [Walk.support_reverse, List.mem_reverse] at hx2
    rcases hs1_in x hx1 with hK1 | hB2 <;> rcases hp₃_in x hx2 with hxu3 | hxw3 | hK3
    · exact (hu3K1 (mem_of_eq_mem hxu3.symm hK1)).elim
    · exact (hw3K1 (mem_of_eq_mem hxw3.symm hK1)).elim
    · exact (Finset.disjoint_left.1 hK13 hK1 hK3).elim
    · exact (hu3B2 (mem_of_eq_mem hxu3.symm hB2)).elim
    · exact hxw3
    · exact (Finset.disjoint_left.1 hK3B2 hK3 hB2).elim
  have hs2_in : ∀ x ∈ s2.support, x ∈ K₁ ∨ x ∈ B₂ ∨ x ∈ K₃ ∨ x = u₃ := fun x hx => by
    rcases (mem_support_append_iff s1 p₃.reverse x).1 hx with h1 | h2
    · exact (hs1_in x h1).imp id Or.inl
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      rcases hp₃_in x h2 with hxu3 | hxw3 | hK3
      · exact Or.inr (Or.inr (Or.inr hxu3))
      · exact Or.inr (Or.inl (mem_of_eq_mem hxw3 hw3B2))
      · exact Or.inr (Or.inr (Or.inl hK3))
  -- Path `s3 : u₃ → a₁` = `Walk.cons hadj23.symm (q₂.append (Walk.cons ha2z (Walk.cons ha1z.symm .nil)))`
  let tail : G.Walk a₂ a₁ := .cons ha2z (.cons ha1z.symm .nil)
  have htail_p : tail.IsPath := by
    rw [Walk.isPath_def]; simp [tail, G.ne_of_adj ha2z, G.ne_of_adj ha1z.symm, h12a.symm]
  let q2_a1 : G.Walk u₂ a₁ := q₂.append tail
  have hq2_a1 : q2_a1.IsPath := isPath_append_of_inter hq₂ htail_p fun x hx1 hx2 => by
    simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
    rcases hq₂_in x hx1 with hxu2 | hK2 <;> rcases hx2 with hxa2 | hxz | hxa1
    · exact (hu2K2 (mem_of_eq_mem (hxu2.symm.trans hxa2) ha2K)).elim
    · exact (hu2z (hxu2.symm.trans hxz)).elim
    · exact (hu2K1 (mem_of_eq_mem (hxu2.symm.trans hxa1) ha1K)).elim
    · exact hxa2
    · exact (hzK2 (mem_of_eq_mem hxz.symm hK2)).elim
    · exact (Finset.disjoint_left.1 hK12 (mem_of_eq_mem hxa1 ha1K) hK2).elim
  let s3 : G.Walk u₃ a₁ := .cons hadj23.symm q2_a1
  have hs3 : s3.IsPath := by
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, hq2_a1.support_nodup⟩
    rcases (mem_support_append_iff q₂ tail u₃).1 hm with h1 | h2
    · rcases hq₂_in u₃ h1 with h | h <;> [exact hu23 h.symm; exact hu3K2 h]
    · simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h | h <;> [exact hu3K2 (mem_of_eq_mem h ha2K); exact hu3z h; exact hu3K1 (mem_of_eq_mem h ha1K)]
  have hs3_in : ∀ x ∈ s3.support, x = u₃ ∨ x = u₂ ∨ x ∈ K₂ ∨ x = z ∨ x = a₁ := fun x hx => by
    simp only [s3, Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hm
    · exact Or.inl rfl
    · rcases (mem_support_append_iff q₂ tail x).1 hm with h1 | h2
      · rcases hq₂_in x h1 with rfl | hK2 <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl hK2))]
      · simp only [tail, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl <;> [exact Or.inr (Or.inr (Or.inl ha2K)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))]
  have hcyc : (s2.append s3).IsCycle := isCycle_append_of_inter hs2 hs3
    (not_mem_of_eq_mem hu3K1 ha1K).symm
    (by have hlen3 : 3 ≤ s3.length := by
          simp only [s3, q2_a1, tail, Walk.length_cons, Walk.length_append, Walk.length_nil]; omega
        omega)
    fun x hx1 hx2 => by
      rcases hs2_in x hx1 with hK1 | hB2 | hK3 | hxu3 <;>
      rcases hs3_in x hx2 with hxu3' | hxu2 | hK2 | hxz | hxa1
      · exact (hu3K1 (mem_of_eq_mem hxu3'.symm hK1)).elim
      · exact (hu2K1 (mem_of_eq_mem hxu2.symm hK1)).elim
      · exact (Finset.disjoint_left.1 hK12 hK1 hK2).elim
      · exact (hzK1 (mem_of_eq_mem hxz.symm hK1)).elim
      · exact Or.inl hxa1
      · exact (hu3B2 (mem_of_eq_mem hxu3'.symm hB2)).elim
      · exact (hu2B2 (mem_of_eq_mem hxu2.symm hB2)).elim
      · exact (Finset.disjoint_left.1 hK2B2 hK2 hB2).elim
      · exact (hzB2 (mem_of_eq_mem hxz.symm hB2)).elim
      · exact (Finset.disjoint_left.1 hK1B2 (mem_of_eq_mem hxa1 ha1K) hB2).elim
      · exact (hu3K3 (mem_of_eq_mem hxu3'.symm hK3)).elim
      · exact (hu2K3 (mem_of_eq_mem hxu2.symm hK3)).elim
      · exact (Finset.disjoint_left.1 hK23 hK2 hK3).elim
      · exact (hzK3 (mem_of_eq_mem hxz.symm hK3)).elim
      · exact (Finset.disjoint_left.1 hK13 (mem_of_eq_mem hxa1 ha1K) hK3).elim
      · exact Or.inr hxu3
      · exact (hu23 (hxu2.symm.trans hxu3)).elim
      · exact (hu3K2 (mem_of_eq_mem hxu3.symm hK2)).elim
      · exact (hu3z (hxu3.symm.trans hxz)).elim
      · exact (hu3K1 (mem_of_eq_mem (hxu3.symm.trans hxa1) ha1K)).elim
  have hu1_not : u₁ ∉ (s2.append s3).support := by
    rw [mem_support_append_iff]; rintro (h1 | h2)
    · rcases hs2_in u₁ h1 with h | h | h | h
      · exact hu1K1 h
      · exact hu1B2 h
      · exact hu1K3 h
      · exact hu13 h
    · rcases hs3_in u₁ h2 with h | h | h | h | h
      · exact hu13 h
      · exact hu12 h
      · exact hu1K2 h
      · exact hu1z h
      · exact hu1K1 (mem_of_eq_mem h ha1K)
  exact isGoodVertex_of_three_subset hcyc hu1_not
    hu23 (disjoint_ne (by simp [hu2K1]) (Finset.mem_singleton_self u₂) ht1K)
    (disjoint_ne (by simp [hu3K1]) (Finset.mem_singleton_self u₃) ht1K)
    ⟨(mem_support_append_iff s2 s3 u₂).2 (Or.inr (by simp [s3, q2_a1])), hadj12⟩
    ⟨(mem_support_append_iff s2 s3 u₃).2 (Or.inl (Walk.end_mem_support s2)), hadj13⟩
    ⟨(mem_support_append_iff s2 s3 t₁).2 (Or.inl ((mem_support_append_iff s1 p₃.reverse t₁).2
      (Or.inl ((mem_support_append_iff q₁.reverse rB2 t₁).2 (Or.inl (by rw [Walk.support_reverse, List.mem_reverse]; exact ht1q)))))), hu1t1⟩

/-! ### Subcase A, Type III (`3 ≤ W.B₁.card` and `3 ≤ W.B₂.card`) -/
/-! ### Subcase A, Type III (`3 ≤ W.B₁.card` and `3 ≤ W.B₂.card`) -/

set_option maxHeartbeats 1200000 in
lemma t3_branch_d0 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n)
    {z c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃)
    (hzn : G.neighborFinset z = {c₁, c₂, c₃}) (h12' : c₁ ≠ c₂) (h13' : c₁ ≠ c₃) (h23' : c₂ ≠ c₃)
    (h31' : 3 ≤ R.B₁.card) (h32' : 3 ≤ R.B₂.card)
    (heF : (edgesIn G (R.K₁ ∪ {R.u₁, R.w₁})).card = 2 * R.K₁.card + 1) :
    4 ≤ (goodSet G ∩ (R.K₁ ∪ {R.u₁, R.w₁})).card ∨ 1 ≤ (goodSet G ∩ R.K₁).card := by
  obtain ⟨hcvR, _⟩ := branch_edge_count_type3 R hzn h12' h13' h23' h31' h32'
  have hcz1 : G.Adj c₁ z := ((SimpleGraph.mem_neighborFinset G z c₁).1 (hzn.symm ▸ by simp)).symm
  have hcz2 : G.Adj c₂ z := ((SimpleGraph.mem_neighborFinset G z c₂).1 (hzn.symm ▸ by simp)).symm
  have hcz3 : G.Adj c₃ z := ((SimpleGraph.mem_neighborFinset G z c₃).1 (hzn.symm ▸ by simp)).symm
  have hR1_2 : IsTwoConnectedSet G R.B₁ := (R.hB₁_shape.resolve_left fun h => by omega).1
  have hR2_2 : IsTwoConnectedSet G R.B₂ := (R.hB₂_shape.resolve_left fun h => by omega).1
  have huK1 : R.u₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₁
  have hwK1 : R.w₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₂ h R.hw₁
  have huK2 : R.u₂ ∉ R.K₂ := fun h => Finset.disjoint_left.1 R.hK₂B₁ h R.hu₂
  have hwK3 : R.w₃ ∉ R.K₃ := fun h => Finset.disjoint_left.1 R.hK₃B₂ h R.hw₃
  have huw : R.u₁ ≠ R.w₁ := disjoint_ne R.hB12 R.hu₁ R.hw₁
  have huz : R.u₁ ≠ z := (not_mem_of_eq_mem R.hzB₁ R.hu₁).symm
  have hwz : R.w₁ ≠ z := (not_mem_of_eq_mem R.hzB₂ R.hw₁).symm
  have hltK : R.K₁.card + 3 < n := by omega
  obtain ⟨rB1, hrB1p, hrB1i⟩ := path_in_B hR1_2 R.hu₁ R.hu₂
  obtain ⟨rB2, hrB2p, hrB2i⟩ := path_in_B hR2_2 R.hw₁ R.hw₃
  obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₂) R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
  obtain ⟨q3w, hq3wp, hq3wi⟩ := dropUntil_a_rev_in (fun h => Finset.disjoint_left.1 R.hK₃B₁ h R.hu₃) R.hK₃_a R.hp₃_path R.ha₃_p₃ R.hp₃_in
  -- `pA : u₁ → z` via `B₁, K₂`; `pB : w₁ → z` via `B₂, K₃`.
  let pA : G.Walk R.u₁ z := rB1.append (q2u.append (.cons hcz2 .nil))
  let pB : G.Walk R.w₁ z := rB2.append (q3w.append (.cons hcz3 .nil))
  have hq2z : (q2u.append (.cons hcz2 .nil)).IsPath := isPath_append_of_inter hq2up
    (by rw [Walk.isPath_def]; simp [G.ne_of_adj hcz2]) fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with hxc | hxz
      · exact hxc
      · rcases hq2ui x hx1 with h | h <;> [exact ((not_mem_of_eq_mem R.hzB₁ R.hu₂) (hxz.symm.trans h)).elim; exact (R.hzK₂ (mem_of_eq_mem hxz.symm h)).elim]
  have hq3z : (q3w.append (.cons hcz3 .nil)).IsPath := isPath_append_of_inter hq3wp
    (by rw [Walk.isPath_def]; simp [G.ne_of_adj hcz3]) fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with hxc | hxz
      · exact hxc
      · rcases hq3wi x hx1 with h | h <;> [exact ((not_mem_of_eq_mem R.hzB₂ R.hw₃) (hxz.symm.trans h)).elim; exact (R.hzK₃ (mem_of_eq_mem hxz.symm h)).elim]
  have hpAp : pA.IsPath := isPath_append_of_inter hrB1p hq2z fun x hx1 hx2 => by
    have hB1 := hrB1i x hx1
    rcases (mem_support_append_iff q2u _ x).1 hx2 with h1 | h2
    · rcases hq2ui x h1 with h | h <;> [exact h; exact (Finset.disjoint_left.1 R.hK₂B₁ h hB1).elim]
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h <;> [exact (Finset.disjoint_left.1 R.hK₂B₁ (mem_of_eq_mem h R.hK₂_a) hB1).elim; exact (R.hzB₁ (mem_of_eq_mem h.symm hB1)).elim]
  have hpBp : pB.IsPath := isPath_append_of_inter hrB2p hq3z fun x hx1 hx2 => by
    have hB2 := hrB2i x hx1
    rcases (mem_support_append_iff q3w _ x).1 hx2 with h1 | h2
    · rcases hq3wi x h1 with h | h <;> [exact h; exact (Finset.disjoint_left.1 R.hK₃B₂ h hB2).elim]
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h <;> [exact (Finset.disjoint_left.1 R.hK₃B₂ (mem_of_eq_mem h R.hK₃_a) hB2).elim; exact (R.hzB₂ (mem_of_eq_mem h.symm hB2)).elim]
  have hpAi : ∀ x ∈ pA.support, x ∈ R.B₁ ∨ x ∈ R.K₂ ∨ x = z := fun x hx => by
    rcases (mem_support_append_iff rB1 _ x).1 hx with h1 | h2
    · exact Or.inl (hrB1i x h1)
    · rcases (mem_support_append_iff q2u _ x).1 h2 with h2' | h2'
      · rcases hq2ui x h2' with rfl | hK2 <;> [exact Or.inl R.hu₂; exact Or.inr (Or.inl hK2)]
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2'
        rcases h2' with rfl | rfl <;> [exact Or.inr (Or.inl R.hK₂_a); exact Or.inr (Or.inr rfl)]
  have hpBi : ∀ x ∈ pB.support, x ∈ R.B₂ ∨ x ∈ R.K₃ ∨ x = z := fun x hx => by
    rcases (mem_support_append_iff rB2 _ x).1 hx with h1 | h2
    · exact Or.inl (hrB2i x h1)
    · rcases (mem_support_append_iff q3w _ x).1 h2 with h2' | h2'
      · rcases hq3wi x h2' with rfl | hK3 <;> [exact Or.inl R.hw₃; exact Or.inr (Or.inl hK3)]
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2'
        rcases h2' with rfl | rfl <;> [exact Or.inr (Or.inl R.hK₃_a); exact Or.inr (Or.inr rfl)]
  let r_uw : G.Walk R.u₁ R.w₁ := pA.append pB.reverse
  let r_ua : G.Walk R.u₁ c₁ := pA.append (.cons hcz1.symm .nil)
  let r_wa : G.Walk R.w₁ c₁ := pB.append (.cons hcz1.symm .nil)
  have hruw : r_uw.IsPath := isPath_append_of_inter hpAp hpBp.reverse fun x hx1 hx2 => by
    rw [Walk.support_reverse, List.mem_reverse] at hx2
    rcases hpAi x hx1 with h1 | h1 | h1 <;> rcases hpBi x hx2 with h2 | h2 | h2
    · exact (Finset.disjoint_left.1 R.hB12 h1 h2).elim
    · exact (Finset.disjoint_left.1 R.hK₃B₁ h2 h1).elim
    · exact (R.hzB₁ (mem_of_eq_mem h2.symm h1)).elim
    · exact (Finset.disjoint_left.1 R.hK₂B₂ h1 h2).elim
    · exact (Finset.disjoint_left.1 R.hK23 h1 h2).elim
    · exact (R.hzK₂ (mem_of_eq_mem h2.symm h1)).elim
    · exact (R.hzB₂ (mem_of_eq_mem h1.symm h2)).elim
    · exact (R.hzK₃ (mem_of_eq_mem h1.symm h2)).elim
    · exact h1
  have hrua : r_ua.IsPath := isPath_append_of_inter hpAp (by rw [Walk.isPath_def]; simp [G.ne_of_adj hcz1.symm])
    fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with hxz | hxc
      · exact hxz
      · rcases hpAi x hx1 with h1 | h1 | h1
        · exact (Finset.disjoint_left.1 R.hK₁B₁ (mem_of_eq_mem hxc R.hK₁_a) h1).elim
        · exact (Finset.disjoint_left.1 R.hK12 (mem_of_eq_mem hxc R.hK₁_a) h1).elim
        · exact (R.hzK₁ (mem_of_eq_mem (h1.symm.trans hxc) R.hK₁_a)).elim
  have hrwa : r_wa.IsPath := isPath_append_of_inter hpBp (by rw [Walk.isPath_def]; simp [G.ne_of_adj hcz1.symm])
    fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with hxz | hxc
      · exact hxz
      · rcases hpBi x hx1 with h1 | h1 | h1
        · exact (Finset.disjoint_left.1 R.hK₁B₂ (mem_of_eq_mem hxc R.hK₁_a) h1).elim
        · exact (Finset.disjoint_left.1 R.hK13 (mem_of_eq_mem hxc R.hK₁_a) h1).elim
        · exact (R.hzK₁ (mem_of_eq_mem (h1.symm.trans hxc) R.hK₁_a)).elim
  have hnot_F_A : ∀ x ∈ pA.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.u₁ := fun x hx hxF => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
    rcases hpAi x hx with h1 | h1 | h1 <;> rcases hxF with h2 | h2 | h2
    · exact (Finset.disjoint_left.1 R.hK₁B₁ h2 h1).elim
    · exact h2
    · exact (Finset.disjoint_left.1 R.hB12 h1 (mem_of_eq_mem h2 R.hw₁)).elim
    · exact (Finset.disjoint_left.1 R.hK12 h2 h1).elim
    · exact (Finset.disjoint_left.1 R.hK₂B₁ h1 (mem_of_eq_mem h2 R.hu₁)).elim
    · exact (Finset.disjoint_left.1 R.hK₂B₂ h1 (mem_of_eq_mem h2 R.hw₁)).elim
    · exact (R.hzK₁ (mem_of_eq_mem h1.symm h2)).elim
    · exact (huz (h2.symm.trans h1)).elim
    · exact (hwz (h2.symm.trans h1)).elim
  have hnot_F_B : ∀ x ∈ pB.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.w₁ := fun x hx hxF => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
    rcases hpBi x hx with h1 | h1 | h1 <;> rcases hxF with h2 | h2 | h2
    · exact (Finset.disjoint_left.1 R.hK₁B₂ h2 h1).elim
    · exact (Finset.disjoint_left.1 R.hB12 (mem_of_eq_mem h2 R.hu₁) h1).elim
    · exact h2
    · exact (Finset.disjoint_left.1 R.hK13 h2 h1).elim
    · exact (Finset.disjoint_left.1 R.hK₃B₁ h1 (mem_of_eq_mem h2 R.hu₁)).elim
    · exact (Finset.disjoint_left.1 R.hK₃B₂ h1 (mem_of_eq_mem h2 R.hw₁)).elim
    · exact (R.hzK₁ (mem_of_eq_mem h1.symm h2)).elim
    · exact (huz (h2.symm.trans h1)).elim
    · exact (hwz (h2.symm.trans h1)).elim
  exact branch_good_ge_one_d0 ih.1 h3 huw huz hwz huK1 hwK1 R.hzK₁ R.hK₁_a hcz1 hltK
    R.hbound₁ heF r_uw hruw
    (fun x hx hxF => by
      rcases (mem_support_append_iff pA pB.reverse x).1 hx with h1 | h2
      · exact Or.inl (hnot_F_A x h1 hxF)
      · rw [Walk.support_reverse, List.mem_reverse] at h2; exact Or.inr (hnot_F_B x h2 hxF))
    ((mem_support_append_iff pA pB.reverse z).2 (Or.inl (Walk.end_mem_support pA)))
    r_ua hrua
    (fun x hx hxF => by
      rcases (mem_support_append_iff pA _ x).1 hx with h1 | h2
      · exact Or.inl (hnot_F_A x h1 hxF)
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
          rcases hxF with hK | hu | hw <;> [exact (R.hzK₁ (mem_of_eq_mem h.symm hK)).elim; exact (huz (hu.symm.trans h)).elim; exact (hwz (hw.symm.trans h)).elim]
        · exact Or.inr h)
    (two_le_length_of_mem_interior r_ua ((mem_support_append_iff pA _ z).2 (Or.inl (Walk.end_mem_support pA))) huz.symm (not_mem_of_eq_mem R.hzK₁ R.hK₁_a))
    r_wa hrwa
    (fun x hx hxF => by
      rcases (mem_support_append_iff pB _ x).1 hx with h1 | h2
      · exact Or.inl (hnot_F_B x h1 hxF)
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
          rcases hxF with hK | hu | hw <;> [exact (R.hzK₁ (mem_of_eq_mem h.symm hK)).elim; exact (huz (hu.symm.trans h)).elim; exact (hwz (hw.symm.trans h)).elim]
        · exact Or.inr h)
    (two_le_length_of_mem_interior r_wa ((mem_support_append_iff pB _ z).2 (Or.inl (Walk.end_mem_support pB))) hwz.symm (not_mem_of_eq_mem R.hzK₁ R.hK₁_a))

set_option maxHeartbeats 1600000 in
lemma t3_B1_tight {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n)
    {z c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃)
    (hzn : G.neighborFinset z = {c₁, c₂, c₃}) (h12' : c₁ ≠ c₂) (h13' : c₁ ≠ c₃) (h23' : c₂ ≠ c₃)
    (h31' : 3 ≤ R.B₁.card) (h32' : 3 ≤ R.B₂.card)
    (heB1 : (edgesIn G R.B₁).card = 2 * R.B₁.card - 3) :
    2 ≤ (goodSet G ∩ R.B₁).card ∧
    (∀ u ∈ ({R.u₁, R.u₂, R.u₃} : Finset V), 1 ≤ (goodSet G ∩ (R.B₁.erase u)).card) := by
  obtain ⟨hcvR, _⟩ := branch_edge_count_type3 R hzn h12' h13' h23' h31' h32'
  have hcz1 : G.Adj c₁ z := ((SimpleGraph.mem_neighborFinset G z c₁).1 (hzn.symm ▸ by simp)).symm
  have hcz2 : G.Adj c₂ z := ((SimpleGraph.mem_neighborFinset G z c₂).1 (hzn.symm ▸ by simp)).symm
  have hcz3 : G.Adj c₃ z := ((SimpleGraph.mem_neighborFinset G z c₃).1 (hzn.symm ▸ by simp)).symm
  have hR2_2 : IsTwoConnectedSet G R.B₂ := (R.hB₂_shape.resolve_left fun h => by omega).1
  obtain ⟨_, hu12', hu13', hu23'⟩ := R.hB₁_shape.resolve_left fun h => by omega
  obtain ⟨_, hw12', hw13', hw23'⟩ := R.hB₂_shape.resolve_left fun h => by omega
  have hltB1 : R.B₁.card < n := by omega
  have hnonadj_pair : ∀ {d₁ d₂ d₃ : V} (T : WMDecompG G z d₁ d₂ d₃),
      G.neighborFinset z = {d₁, d₂, d₃} → d₁ ≠ d₂ → d₁ ≠ d₃ → d₂ ≠ d₃ →
      3 ≤ T.B₁.card → 3 ≤ T.B₂.card →
      (edgesIn G T.B₁).card = 2 * T.B₁.card - 3 → ¬ G.Adj T.u₁ T.u₂ →
      2 ≤ (goodSet G ∩ (T.B₁ \ {T.u₁, T.u₂})).card := by
    intro d₁ d₂ d₃ T hznT h12T h13T h23T h31T h32T heT hnadj
    have hdz1 : G.Adj d₁ z := ((SimpleGraph.mem_neighborFinset G z d₁).1 (hznT.symm ▸ by simp)).symm
    have hdz2 : G.Adj d₂ z := ((SimpleGraph.mem_neighborFinset G z d₂).1 (hznT.symm ▸ by simp)).symm
    have hT12 : T.u₁ ≠ T.u₂ := (T.hB₁_shape.resolve_left fun h => by omega).2.1
    have hB4 : 4 ≤ T.B₁.card := by
      by_contra hlt4
      have hc3 : T.B₁.card = 3 := by omega
      have hsub : T.B₁ ⊆ {T.u₁, T.u₂, T.u₃} := Finset.eq_of_subset_of_card_le
        (fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> [exact T.hu₁; exact T.hu₂; exact T.hu₃])
        (by have := (T.hB₁_shape.resolve_left fun h => by omega).2
            simp [this.1, this.2.1, this.2.2]; omega) |>.symm.subset
      have hsubE : edgesIn G T.B₁ ⊆ {s(T.u₁, T.u₃), s(T.u₂, T.u₃)} := fun e he => by
        rw [mem_edgesIn] at he
        induction e using Sym2.ind with | _ x y =>
        have hx := hsub (he.2 x (by simp)); have hy := hsub (he.2 y (by simp))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
          | exact (G.loopless.irrefl _ he.1).elim
          | exact (hnadj he.1).elim | exact (hnadj he.1.symm).elim
          | simp [Sym2.eq_swap]
      have hle := (Finset.card_le_card hsubE).trans Finset.card_le_two
      omega
    obtain ⟨hcvT, _⟩ := branch_edge_count_type3 T hznT h12T h13T h23T h31T h32T
    obtain ⟨q1u, hq1up, hq1ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 T.hK₁B₂ h T.hw₁) T.hK₁_a T.hp₁_path T.ha₁_p₁ T.hp₁_in
    obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 T.hK₂B₂ h T.hw₂) T.hK₂_a T.hp₂_path T.ha₂_p₂ T.hp₂_in
    let mid : G.Walk d₁ T.u₂ := .cons hdz1 (.cons hdz2.symm q2u.reverse)
    have hmid_p : mid.IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, by rw [Walk.support_reverse]; exact List.nodup_reverse.2 hq2up.support_nodup⟩
      · simp only [List.mem_cons, Walk.support_reverse, List.mem_reverse, not_or]
        exact ⟨G.ne_of_adj hdz1, fun hm => by
          rcases hq2ui d₁ hm with h | h <;> [exact Finset.disjoint_left.1 T.hK₁B₁ T.hK₁_a (mem_of_eq_mem h T.hu₂); exact Finset.disjoint_left.1 T.hK12 T.hK₁_a h]⟩
      · rw [Walk.support_reverse, List.mem_reverse]; intro hm
        rcases hq2ui z hm with h | h <;> [exact T.hzB₁ (mem_of_eq_mem h T.hu₂); exact T.hzK₂ h]
    let r : G.Walk T.u₁ T.u₂ := q1u.append mid
    have hrp : r.IsPath := isPath_append_of_inter hq1up hmid_p fun x hx1 hx2 => by
      simp only [mid, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx2
      rcases hq1ui x hx1 with hxu1 | hK1 <;> rcases hx2 with hxd1 | hxz | h2'
      · exact (Finset.disjoint_left.1 T.hK₁B₁ (mem_of_eq_mem (hxu1.symm.trans hxd1) T.hK₁_a) T.hu₁).elim
      · exact (T.hzB₁ (mem_of_eq_mem (hxz.symm.trans hxu1) T.hu₁)).elim
      · rcases hq2ui x h2' with hxu2 | hK2
        · exact (hT12 (hxu1.symm.trans hxu2)).elim
        · exact (Finset.disjoint_left.1 T.hK₂B₁ hK2 (mem_of_eq_mem hxu1 T.hu₁)).elim
      · exact hxd1
      · exact (T.hzK₁ (mem_of_eq_mem hxz.symm hK1)).elim
      · rcases hq2ui x h2' with hxu2 | hK2
        · exact (Finset.disjoint_left.1 T.hK₁B₁ hK1 (mem_of_eq_mem hxu2 T.hu₂)).elim
        · exact (Finset.disjoint_left.1 T.hK12 hK1 hK2).elim
    exact two_good_in_set_nonadj ih (by omega) hB4 T.hu₁ T.hu₂ hT12 hnadj heT r hrp fun x hx hxB => by
      rcases (mem_support_append_iff q1u mid x).1 hx with h1 | h2
      · rcases hq1ui x h1 with h | h <;> [exact Or.inl h; exact (Finset.disjoint_left.1 T.hK₁B₁ h hxB).elim]
      · simp only [mid, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2
        rcases h2 with h | h | h2'
        · exact (Finset.disjoint_left.1 T.hK₁B₁ (mem_of_eq_mem h T.hK₁_a) hxB).elim
        · exact (T.hzB₁ (mem_of_eq_mem h.symm hxB)).elim
        · rcases hq2ui x h2' with h | h <;> [exact Or.inr h; exact (Finset.disjoint_left.1 T.hK₂B₁ h hxB).elim]
  by_cases h12e : ¬ G.Adj R.u₁ R.u₂
  · have h2 := hnonadj_pair R hzn h12' h13' h23' h31' h32' heB1 h12e
    have hsubB : goodSet G ∩ (R.B₁ \ {R.u₁, R.u₂}) ⊆ goodSet G ∩ R.B₁ :=
      Finset.inter_subset_inter_left Finset.sdiff_subset
    refine ⟨h2.trans (Finset.card_le_card hsubB), fun u _ => ?_⟩
    have hsd := Finset.card_sdiff_add_card_inter (goodSet G ∩ (R.B₁ \ {R.u₁, R.u₂})) ({u} : Finset V)
    have hle1 : ((goodSet G ∩ (R.B₁ \ {R.u₁, R.u₂})) ∩ {u}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hsub' : (goodSet G ∩ (R.B₁ \ {R.u₁, R.u₂})) \ {u} ⊆ goodSet G ∩ R.B₁.erase u := fun x hx => by
      rcases Finset.mem_sdiff.1 hx with ⟨hx1, hxu⟩
      exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx1).1, Finset.mem_erase.2 ⟨by simpa using hxu, (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx1).2).1⟩⟩
    exact (by omega : 1 ≤ ((goodSet G ∩ (R.B₁ \ {R.u₁, R.u₂})) \ {u}).card).trans (Finset.card_le_card hsub')
  by_cases h23e : ¬ G.Adj R.u₂ R.u₃
  · have hzn2 : G.neighborFinset z = {c₂, c₃, c₁} := hzn.trans (finset_triple_rot _ _ _)
    have h2 : 2 ≤ (goodSet G ∩ (R.B₁ \ {R.u₂, R.u₃})).card :=
      hnonadj_pair R.rot hzn2 h23' h12'.symm h13'.symm h31' h32' heB1 h23e
    have hsubB : goodSet G ∩ (R.B₁ \ {R.u₂, R.u₃}) ⊆ goodSet G ∩ R.B₁ :=
      Finset.inter_subset_inter_left Finset.sdiff_subset
    refine ⟨h2.trans (Finset.card_le_card hsubB), fun u _ => ?_⟩
    have hsd := Finset.card_sdiff_add_card_inter (goodSet G ∩ (R.B₁ \ {R.u₂, R.u₃})) ({u} : Finset V)
    have hle1 : ((goodSet G ∩ (R.B₁ \ {R.u₂, R.u₃})) ∩ {u}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hsub' : (goodSet G ∩ (R.B₁ \ {R.u₂, R.u₃})) \ {u} ⊆ goodSet G ∩ R.B₁.erase u := fun x hx => by
      rcases Finset.mem_sdiff.1 hx with ⟨hx1, hxu⟩
      exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx1).1, Finset.mem_erase.2 ⟨by simpa using hxu, (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx1).2).1⟩⟩
    exact (by omega : 1 ≤ ((goodSet G ∩ (R.B₁ \ {R.u₂, R.u₃})) \ {u}).card).trans (Finset.card_le_card hsub')
  by_cases h31e : ¬ G.Adj R.u₃ R.u₁
  · have hzn3 : G.neighborFinset z = {c₃, c₁, c₂} := hzn.trans ((finset_triple_rot _ _ _).trans (finset_triple_rot _ _ _))
    have h2 : 2 ≤ (goodSet G ∩ (R.B₁ \ {R.u₃, R.u₁})).card :=
      hnonadj_pair R.rot.rot hzn3 h13'.symm h23'.symm h12' h31' h32' heB1 h31e
    have hsubB : goodSet G ∩ (R.B₁ \ {R.u₃, R.u₁}) ⊆ goodSet G ∩ R.B₁ :=
      Finset.inter_subset_inter_left Finset.sdiff_subset
    refine ⟨h2.trans (Finset.card_le_card hsubB), fun u _ => ?_⟩
    have hsd := Finset.card_sdiff_add_card_inter (goodSet G ∩ (R.B₁ \ {R.u₃, R.u₁})) ({u} : Finset V)
    have hle1 : ((goodSet G ∩ (R.B₁ \ {R.u₃, R.u₁})) ∩ {u}).card ≤ 1 :=
      (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    have hsub' : (goodSet G ∩ (R.B₁ \ {R.u₃, R.u₁})) \ {u} ⊆ goodSet G ∩ R.B₁.erase u := fun x hx => by
      rcases Finset.mem_sdiff.1 hx with ⟨hx1, hxu⟩
      exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx1).1, Finset.mem_erase.2 ⟨by simpa using hxu, (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx1).2).1⟩⟩
    exact (by omega : 1 ≤ ((goodSet G ∩ (R.B₁ \ {R.u₃, R.u₁})) \ {u}).card).trans (Finset.card_le_card hsub')
  -- `{R.u₁, R.u₂, R.u₃}` is a triangle `K₃`: ALL 3 of `R.u₁, R.u₂, R.u₃` are good!
  push Not at h12e h23e h31e
  have hg_u1_rot : ∀ {d₁ d₂ d₃ : V} (T : WMDecompG G z d₁ d₂ d₃),
      G.neighborFinset z = {d₁, d₂, d₃} → d₁ ≠ d₂ → d₁ ≠ d₃ → d₂ ≠ d₃ →
      3 ≤ T.B₁.card → 3 ≤ T.B₂.card →
      G.Adj T.u₁ T.u₂ → G.Adj T.u₁ T.u₃ → G.Adj T.u₂ T.u₃ →
      IsGoodVertex G T.u₁ := by
    intro d₁ d₂ d₃ T hznT h12T h13T h23T h31T h32T ha12 ha13 ha23
    have hdz1 : G.Adj d₁ z := ((SimpleGraph.mem_neighborFinset G z d₁).1 (hznT.symm ▸ by simp)).symm
    have hdz2 : G.Adj d₂ z := ((SimpleGraph.mem_neighborFinset G z d₂).1 (hznT.symm ▸ by simp)).symm
    have hT2_2 : IsTwoConnectedSet G T.B₂ := (T.hB₂_shape.resolve_left fun h => by omega).1
    obtain ⟨_, hu12T, hu13T, hu23T⟩ := T.hB₁_shape.resolve_left fun h => by omega
    obtain ⟨_, hw12T, hw13T, hw23T⟩ := T.hB₂_shape.resolve_left fun h => by omega
    obtain ⟨t₁, ht1K, hu1t1, q₁, hq1p, ht1q, hq1i⟩ := (path_in_branch_hitting_neighbor h3
      (disjoint_ne T.hB12 T.hu₁ T.hw₁) (not_mem_of_eq_mem T.hzB₁ T.hu₁).symm (not_mem_of_eq_mem T.hzB₂ T.hw₁).symm
      (fun h => Finset.disjoint_left.1 T.hK₁B₁ h T.hu₁) (fun h => Finset.disjoint_left.1 T.hK₁B₂ h T.hw₁)
      T.hzK₁ T.hK₁_a T.hbound₁ T.hp₁_path T.ha₁_p₁ T.hp₁_in).2
    obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 T.hK₂B₂ h T.hw₂) T.hK₂_a T.hp₂_path T.ha₂_p₂ T.hp₂_in
    obtain ⟨rB2, hrB2p, hrB2i⟩ := (hT2_2.2 T.w₂ T.hw₂).2 T.w₁ (Finset.mem_erase.2 ⟨hw12T, T.hw₁⟩) T.w₃ (Finset.mem_erase.2 ⟨hw23T.symm, T.hw₃⟩)
    exact good_u1_of_K3_branches hu12T hu13T hu23T ha12 ha13 ha23 hdz1 hdz2 h12T
      T.hK₁_a T.hK₂_a ht1K hu1t1 T.hzK₁ T.hzK₂ T.hzK₃ T.hK12 T.hK13 T.hK23
      T.hK₁B₂ T.hK₂B₂ T.hK₃B₂ T.hzB₂
      (fun h => Finset.disjoint_left.1 T.hK₁B₁ h T.hu₁) (fun h => Finset.disjoint_left.1 T.hK₂B₁ h T.hu₁)
      (fun h => Finset.disjoint_left.1 T.hK₃B₁ h T.hu₁) (fun h => Finset.disjoint_left.1 T.hB12 T.hu₁ h) (not_mem_of_eq_mem T.hzB₁ T.hu₁).symm
      (fun h => Finset.disjoint_left.1 T.hK₁B₁ h T.hu₂) (fun h => Finset.disjoint_left.1 T.hK₂B₁ h T.hu₂)
      (fun h => Finset.disjoint_left.1 T.hK₃B₁ h T.hu₂) (fun h => Finset.disjoint_left.1 T.hB12 T.hu₂ h) (not_mem_of_eq_mem T.hzB₁ T.hu₂).symm
      (fun h => Finset.disjoint_left.1 T.hK₁B₁ h T.hu₃) (fun h => Finset.disjoint_left.1 T.hK₂B₁ h T.hu₃)
      (fun h => Finset.disjoint_left.1 T.hK₃B₁ h T.hu₃) (fun h => Finset.disjoint_left.1 T.hB12 T.hu₃ h) (not_mem_of_eq_mem T.hzB₁ T.hu₃).symm
      T.hw₁ T.hw₃ q₁ hq1p ht1q hq1i rB2 hrB2p (fun x hx => Finset.mem_of_mem_erase (hrB2i x hx))
      T.p₃ T.hp₃_path T.hp₃_in q2u hq2up hq2ui
  have hgu1 : IsGoodVertex G R.u₁ := hg_u1_rot R hzn h12' h13' h23' h31' h32' h12e h31e.symm h23e
  have hgu2 : IsGoodVertex G R.u₂ := hg_u1_rot R.rot (hzn.trans (finset_triple_rot _ _ _)) h23' h12'.symm h13'.symm h31' h32' h23e h12e.symm h31e
  have hgu3 : IsGoodVertex G R.u₃ := hg_u1_rot R.rot.rot (hzn.trans ((finset_triple_rot _ _ _).trans (finset_triple_rot _ _ _))) h13'.symm h23'.symm h12' h31' h32' h31e h23e.symm h12e
  have h3sub : ({R.u₁, R.u₂, R.u₃} : Finset V) ⊆ goodSet G ∩ R.B₁ := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgu1, R.hu₁⟩
    · exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgu2, R.hu₂⟩
    · exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgu3, R.hu₃⟩
  have hc3 : ({R.u₁, R.u₂, R.u₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hu12', hu13']), Finset.card_pair hu23']
  have h3g : 3 ≤ (goodSet G ∩ R.B₁).card := hc3 ▸ Finset.card_le_card h3sub
  refine ⟨by omega, fun u _ => ?_⟩
  have hsd := Finset.card_sdiff_add_card_inter (goodSet G ∩ R.B₁) ({u} : Finset V)
  have hle1 : ((goodSet G ∩ R.B₁) ∩ {u}).card ≤ 1 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  have hsub' : (goodSet G ∩ R.B₁) \ {u} ⊆ goodSet G ∩ R.B₁.erase u := fun x hx => by
    rcases Finset.mem_sdiff.1 hx with ⟨hx1, hxu⟩
    exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx1).1, Finset.mem_erase.2 ⟨by simpa using hxu, (Finset.mem_inter.1 hx1).2⟩⟩
  exact (by omega : 1 ≤ ((goodSet G ∩ R.B₁) \ {u}).card).trans (Finset.card_le_card hsub')

set_option maxHeartbeats 1600000 in
/-- Type III (`3 ≤ B₁.card`, `3 ≤ B₂.card`): proves `5 ≤ (goodSet G).card` for `e ∈ {2n - 2, 2n - 1}`. -/
lemma subcase_type3 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n)
    (he : G.edgeFinset.card = 2 * Fintype.card V - 2 ∨ G.edgeFinset.card = 2 * Fintype.card V - 1)
    {z a₁ a₂ a₃ : V} (hz_n : G.neighborFinset z = {a₁, a₂, a₃})
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (W : WMDecompG G z a₁ a₂ a₃) (h31 : 3 ≤ W.B₁.card) (h32 : 3 ≤ W.B₂.card) :
    5 ≤ (goodSet G).card := by
  have haz1 : G.Adj a₁ z := ((SimpleGraph.mem_neighborFinset G z a₁).1 (hz_n.symm ▸ by simp)).symm
  have haz2 : G.Adj a₂ z := ((SimpleGraph.mem_neighborFinset G z a₂).1 (hz_n.symm ▸ by simp)).symm
  have haz3 : G.Adj a₃ z := ((SimpleGraph.mem_neighborFinset G z a₃).1 (hz_n.symm ▸ by simp)).symm
  obtain ⟨hcv, hec⟩ := branch_edge_count_type3 W hz_n h12 h13 h23 h31 h32
  have hB1_2 : IsTwoConnectedSet G W.B₁ := (W.hB₁_shape.resolve_left fun h => by omega).1
  have hB2_2 : IsTwoConnectedSet G W.B₂ := (W.hB₂_shape.resolve_left fun h => by omega).1
  obtain ⟨_, hu12, hu13, hu23⟩ := W.hB₁_shape.resolve_left fun h => by omega
  obtain ⟨_, hw12, hw13, hw23⟩ := W.hB₂_shape.resolve_left fun h => by omega
  -- Helper: `1 ≤ |goodSet G ∩ K₁|` (or `4 ≤ |goodSet G ∩ F₁|`) whenever `d₁ = 0`.
  have hbranch_d0 := @t3_branch_d0 V _ _ G _ n ih h3 hlt z
  have hB1_tight := @t3_B1_tight V _ _ G _ n ih h3 hlt z
  -- Now run the completely effortless 5-deficit arithmetic!
  let F₁ : Finset V := W.K₁ ∪ {W.u₁, W.w₁}
  let F₂ : Finset V := W.K₂ ∪ {W.u₂, W.w₂}
  let F₃ : Finset V := W.K₃ ∪ {W.u₃, W.w₃}
  let b₁ : ℤ := 2 * (W.B₁.card : ℤ) - 3 - (edgesIn G W.B₁).card
  let b₂ : ℤ := 2 * (W.B₂.card : ℤ) - 3 - (edgesIn G W.B₂).card
  let d₁ : ℤ := 2 * (W.K₁.card : ℤ) + 1 - (edgesIn G F₁).card
  let d₂ : ℤ := 2 * (W.K₂.card : ℤ) + 1 - (edgesIn G F₂).card
  let d₃ : ℤ := 2 * (W.K₃.card : ℤ) + 1 - (edgesIn G F₃).card
  have hsum : b₁ + b₂ + d₁ + d₂ + d₃ ≤ 0 := by
    dsimp only [b₁, b₂, d₁, d₂, d₃, F₁, F₂, F₃]
    rcases he with he2 | he1 <;> omega
  have hm1p : 1 ≤ W.K₁.card := Finset.card_pos.2 ⟨a₁, W.hK₁_a⟩
  have hm2p : 1 ≤ W.K₂.card := Finset.card_pos.2 ⟨a₂, W.hK₂_a⟩
  have hm3p : 1 ≤ W.K₃.card := Finset.card_pos.2 ⟨a₃, W.hK₃_a⟩
  -- `≤ -2` gives `5` directly via `dense5_of_set`!
  by_cases hb1m2 : b₁ ≤ -2; · exact dense5_of_set (S := W.B₁) ih (by omega) (by omega) (by dsimp only [b₁] at hb1m2; omega)
  by_cases hb2m2 : b₂ ≤ -2; · exact dense5_of_set (S := W.B₂) ih (by omega) (by omega) (by dsimp only [b₂] at hb2m2; omega)
  by_cases hd1m2 : d₁ ≤ -2
  · have huw := disjoint_ne W.hB12 W.hu₁ W.hw₁
    have hFc : F₁.card = W.K₁.card + 2 := by rw [Finset.card_union_of_disjoint (by simp [show W.u₁ ∉ W.K₁ from fun h => Finset.disjoint_left.1 W.hK₁B₁ h W.hu₁, show W.w₁ ∉ W.K₁ from fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁]), Finset.card_pair huw]
    exact dense5_of_set (S := F₁) ih (by omega) (by omega) (by dsimp only [d₁] at hd1m2; omega)
  by_cases hd2m2 : d₂ ≤ -2
  · have huw := disjoint_ne W.hB12 W.hu₂ W.hw₂
    have hFc : F₂.card = W.K₂.card + 2 := by rw [Finset.card_union_of_disjoint (by simp [show W.u₂ ∉ W.K₂ from fun h => Finset.disjoint_left.1 W.hK₂B₁ h W.hu₂, show W.w₂ ∉ W.K₂ from fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₂]), Finset.card_pair huw]
    exact dense5_of_set (S := F₂) ih (by omega) (by omega) (by dsimp only [d₂] at hd2m2; omega)
  by_cases hd3m2 : d₃ ≤ -2
  · have huw := disjoint_ne W.hB12 W.hu₃ W.hw₃
    have hFc : F₃.card = W.K₃.card + 2 := by rw [Finset.card_union_of_disjoint (by simp [show W.u₃ ∉ W.K₃ from fun h => Finset.disjoint_left.1 W.hK₃B₁ h W.hu₃, show W.w₃ ∉ W.K₃ from fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₃]), Finset.card_pair huw]
    exact dense5_of_set (S := F₃) ih (by omega) (by omega) (by dsimp only [d₃] at hd3m2; omega)
  -- Helper for combining disjoint sets!
  have hadd_disj : ∀ {A B : Finset V} {p q : ℕ}, Disjoint A B →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → p + q ≤ (goodSet G).card :=
    fun {A B p q} hAB hp hq => by
      have hd : Disjoint (goodSet G ∩ A) (goodSet G ∩ B) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hAB (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2
      calc p + q ≤ (goodSet G ∩ A).card + (goodSet G ∩ B).card := by omega
        _ = ((goodSet G ∩ A) ∪ (goodSet G ∩ B)).card := (Finset.card_union_of_disjoint hd).symm
        _ ≤ (goodSet G).card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hover1 : ∀ {A B : Finset V} {u : V} {p q : ℕ}, (∀ x ∈ A, x ∈ B → x = u) →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → p + q - 1 ≤ (goodSet G).card :=
    fun {A B u p q} hAB hp hq => by
      have hsub : (goodSet G ∩ A) ∩ (goodSet G ∩ B) ⊆ {u} := fun x hx =>
        Finset.mem_singleton.2 (hAB x (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2)
      have hle1 : ((goodSet G ∩ A) ∩ (goodSet G ∩ B)).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hu := Finset.card_union_add_card_inter (goodSet G ∩ A) (goodSet G ∩ B)
      have hleG : ((goodSet G ∩ A) ∪ (goodSet G ∩ B)).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      omega
  have h4_B1 : b₁ = -1 → 4 ≤ (goodSet G ∩ W.B₁).card := fun h => by
    have hB4 : 4 ≤ W.B₁.card := by
      by_contra hlt4; have hc : W.B₁.card = 3 := by omega
      have hb := card_edgesIn_le_choose2 G W.B₁; rw [hc] at hb; dsimp only [b₁] at h; omega
    exact four_good_of_set ih (by omega) hB4 (by dsimp only [b₁] at h; omega)
  have h4_B2 : b₂ = -1 → 4 ≤ (goodSet G ∩ W.B₂).card := fun h => by
    have hB4 : 4 ≤ W.B₂.card := by
      by_contra hlt4; have hc : W.B₂.card = 3 := by omega
      have hb := card_edgesIn_le_choose2 G W.B₂; rw [hc] at hb; dsimp only [b₂] at h; omega
    exact four_good_of_set ih (by omega) hB4 (by dsimp only [b₂] at h; omega)
  have h4_F1 : d₁ = -1 → 4 ≤ (goodSet G ∩ F₁).card := fun h =>
    four_good_of_dense_branch (G := G) ih.1 (disjoint_ne W.hB12 W.hu₁ W.hw₁)
      (fun hm => Finset.disjoint_left.1 W.hK₁B₁ hm W.hu₁) (fun hm => Finset.disjoint_left.1 W.hK₁B₂ hm W.hw₁)
      (by omega) (by dsimp only [d₁, F₁] at h; omega)
  have h4_F2 : d₂ = -1 → 4 ≤ (goodSet G ∩ F₂).card := fun h =>
    four_good_of_dense_branch (G := G) ih.1 (disjoint_ne W.hB12 W.hu₂ W.hw₂)
      (fun hm => Finset.disjoint_left.1 W.hK₂B₁ hm W.hu₂) (fun hm => Finset.disjoint_left.1 W.hK₂B₂ hm W.hw₂)
      (by omega) (by dsimp only [d₂, F₂] at h; omega)
  have h4_F3 : d₃ = -1 → 4 ≤ (goodSet G ∩ F₃).card := fun h =>
    four_good_of_dense_branch (G := G) ih.1 (disjoint_ne W.hB12 W.hu₃ W.hw₃)
      (fun hm => Finset.disjoint_left.1 W.hK₃B₁ hm W.hu₃) (fun hm => Finset.disjoint_left.1 W.hK₃B₂ hm W.hw₃)
      (by omega) (by dsimp only [d₃, F₃] at h; omega)
  have hq1 : d₁ = 0 → 4 ≤ (goodSet G ∩ F₁).card ∨ 1 ≤ (goodSet G ∩ W.K₁).card := fun h =>
    hbranch_d0 W hz_n h12 h13 h23 h31 h32 (by dsimp only [d₁, F₁] at h; omega)
  have hq2 : d₂ = 0 → 4 ≤ (goodSet G ∩ F₂).card ∨ 1 ≤ (goodSet G ∩ W.K₂).card := fun h =>
    hbranch_d0 W.rot (hz_n.trans (finset_triple_rot _ _ _)) h23 h12.symm h13.symm h31 h32 (by dsimp only [WMDecompG.rot, d₂, F₂] at h ⊢; omega)
  have hq3 : d₃ = 0 → 4 ≤ (goodSet G ∩ F₃).card ∨ 1 ≤ (goodSet G ∩ W.K₃).card := fun h =>
    hbranch_d0 W.rot.rot (hz_n.trans ((finset_triple_rot _ _ _).trans (finset_triple_rot _ _ _))) h13.symm h23.symm h12 h31 h32 (by dsimp only [WMDecompG.rot, d₃, F₃] at h ⊢; omega)
  have hBK_inter : ∀ (B K : Finset V) (u w : V), Disjoint K B → w ∉ B → ∀ x ∈ B, x ∈ K ∪ {u, w} → x = u :=
    fun B K u w hKB hwB x hxB hxF => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
      rcases hxF with hK | rfl | rfl <;> [exact (Finset.disjoint_left.1 hKB hK hxB).elim; rfl; exact (hwB hxB).elim]
  have hFF_disj : ∀ (Ki Kj : Finset V) (ui uj wi wj : V),
      Disjoint Ki Kj → ui ≠ uj → wi ≠ wj →
      ui ∈ W.B₁ → uj ∈ W.B₁ → wi ∈ W.B₂ → wj ∈ W.B₂ →
      Disjoint Ki W.B₁ → Disjoint Ki W.B₂ → Disjoint Kj W.B₁ → Disjoint Kj W.B₂ →
      Disjoint (Ki ∪ {ui, wi}) (Kj ∪ {uj, wj}) :=
    fun Ki Kj ui uj wi wj hKij huij hwij hui huj hwi hwj hKi1 hKi2 hKj1 hKj2 =>
      Finset.disjoint_left.2 fun x hx1 hx2 => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1 with h1 | rfl | rfl <;> rcases hx2 with h2 | h2 | h2
        · exact Finset.disjoint_left.1 hKij h1 h2
        · exact Finset.disjoint_left.1 hKi1 h1 (mem_of_eq_mem h2 huj)
        · exact Finset.disjoint_left.1 hKi2 h1 (mem_of_eq_mem h2 hwj)
        · exact Finset.disjoint_left.1 hKj1 h2 hui
        · exact huij h2
        · exact Finset.disjoint_left.1 W.hB12 hui (mem_of_eq_mem h2 hwj)
        · exact Finset.disjoint_left.1 hKj2 h2 hwi
        · exact Finset.disjoint_left.1 W.hB12 (mem_of_eq_mem h2 huj) hwi
        · exact hwij h2
  have h4B_with_d : ∀ {B K : Finset V} {u w : V}, Disjoint K B → w ∉ B →
      4 ≤ (goodSet G ∩ B).card →
      (4 ≤ (goodSet G ∩ (K ∪ {u, w})).card ∨ 1 ≤ (goodSet G ∩ K).card) → 5 ≤ (goodSet G).card :=
    fun {B K u w} hKB hwB h4B hd => by
      rcases hd with h4F | h1K
      · have := hover1 (hBK_inter B K u w hKB hwB) h4B h4F; omega
      · have := hadd_disj hKB.symm h4B h1K; omega
  -- Case 1: `b₁ = -1`
  by_cases hb1n : b₁ = -1
  · have h41 := h4_B1 hb1n
    by_cases hb2n : b₂ = -1; · have := hadd_disj W.hB12 h41 (h4_B2 hb2n); omega
    by_cases h1le : d₁ ≤ 0
    · exact h4B_with_d (B := W.B₁) (K := W.K₁) (u := W.u₁) (w := W.w₁) W.hK₁B₁ (fun h => Finset.disjoint_left.1 W.hB12 h W.hw₁) h41
        (if h0 : d₁ = 0 then hq1 h0 else Or.inl (h4_F1 (by omega)))
    by_cases h2le : d₂ ≤ 0
    · exact h4B_with_d (B := W.B₁) (K := W.K₂) (u := W.u₂) (w := W.w₂) W.hK₂B₁ (fun h => Finset.disjoint_left.1 W.hB12 h W.hw₂) h41
        (if h0 : d₂ = 0 then hq2 h0 else Or.inl (h4_F2 (by omega)))
    by_cases h3le : d₃ ≤ 0
    · exact h4B_with_d (B := W.B₁) (K := W.K₃) (u := W.u₃) (w := W.w₃) W.hK₃B₁ (fun h => Finset.disjoint_left.1 W.hB12 h W.hw₃) h41
        (if h0 : d₃ = 0 then hq3 h0 else Or.inl (h4_F3 (by omega)))
    omega
  -- Case 2: `b₂ = -1`
  by_cases hb2n : b₂ = -1
  · have h42 := h4_B2 hb2n
    by_cases h1le : d₁ ≤ 0
    · exact h4B_with_d (B := W.B₂) (K := W.K₁) (u := W.w₁) (w := W.u₁) W.hK₁B₂ (fun h => Finset.disjoint_left.1 W.hB12 W.hu₁ h) h42
        (by rw [Finset.pair_comm]; exact if h0 : d₁ = 0 then hq1 h0 else Or.inl (h4_F1 (by omega)))
    by_cases h2le : d₂ ≤ 0
    · exact h4B_with_d (B := W.B₂) (K := W.K₂) (u := W.w₂) (w := W.u₂) W.hK₂B₂ (fun h => Finset.disjoint_left.1 W.hB12 W.hu₂ h) h42
        (by rw [Finset.pair_comm]; exact if h0 : d₂ = 0 then hq2 h0 else Or.inl (h4_F2 (by omega)))
    by_cases h3le : d₃ ≤ 0
    · exact h4B_with_d (B := W.B₂) (K := W.K₃) (u := W.w₃) (w := W.u₃) W.hK₃B₂ (fun h => Finset.disjoint_left.1 W.hB12 W.hu₃ h) h42
        (by rw [Finset.pair_comm]; exact if h0 : d₃ = 0 then hq3 h0 else Or.inl (h4_F3 (by omega)))
    omega
  -- Case 3: some `dᵢ = -1` (`b₁, b₂ ≥ 0` forces another `dⱼ ≤ 0`!)
  have hF_with_F : ∀ {Ki Kj : Finset V} {ui uj wi wj : V},
      Disjoint Ki Kj → ui ≠ uj → wi ≠ wj →
      ui ∈ W.B₁ → uj ∈ W.B₁ → wi ∈ W.B₂ → wj ∈ W.B₂ →
      Disjoint Ki W.B₁ → Disjoint Ki W.B₂ → Disjoint Kj W.B₁ → Disjoint Kj W.B₂ →
      4 ≤ (goodSet G ∩ (Ki ∪ {ui, wi})).card →
      (4 ≤ (goodSet G ∩ (Kj ∪ {uj, wj})).card ∨ 1 ≤ (goodSet G ∩ Kj).card) → 5 ≤ (goodSet G).card :=
    fun {Ki Kj ui uj wi wj} hKij huij hwij hui huj hwi hwj hKi1 hKi2 hKj1 hKj2 h4i hdj => by
      have hd := hFF_disj Ki Kj ui uj wi wj hKij huij hwij hui huj hwi hwj hKi1 hKi2 hKj1 hKj2
      rcases hdj with h4j | h1j
      · have := hadd_disj hd h4i h4j; omega
      · have := hadd_disj (hd.mono_right Finset.subset_union_left) h4i h1j; omega
  by_cases hd1n : d₁ = -1
  · have h41 := h4_F1 hd1n
    by_cases h2le : d₂ ≤ 0
    · exact hF_with_F W.hK12 hu12 hw12 W.hu₁ W.hu₂ W.hw₁ W.hw₂ W.hK₁B₁ W.hK₁B₂ W.hK₂B₁ W.hK₂B₂ h41
        (if h0 : d₂ = 0 then hq2 h0 else Or.inl (h4_F2 (by omega)))
    by_cases h3le : d₃ ≤ 0
    · exact hF_with_F W.hK13 hu13 hw13 W.hu₁ W.hu₃ W.hw₁ W.hw₃ W.hK₁B₁ W.hK₁B₂ W.hK₃B₁ W.hK₃B₂ h41
        (if h0 : d₃ = 0 then hq3 h0 else Or.inl (h4_F3 (by omega)))
    omega
  by_cases hd2n : d₂ = -1
  · have h42 := h4_F2 hd2n
    by_cases h1le : d₁ ≤ 0
    · exact hF_with_F W.hK12.symm hu12.symm hw12.symm W.hu₂ W.hu₁ W.hw₂ W.hw₁ W.hK₂B₁ W.hK₂B₂ W.hK₁B₁ W.hK₁B₂ h42
        (if h0 : d₁ = 0 then hq1 h0 else Or.inl (h4_F1 (by omega)))
    by_cases h3le : d₃ ≤ 0
    · exact hF_with_F W.hK23 hu23 hw23 W.hu₂ W.hu₃ W.hw₂ W.hw₃ W.hK₂B₁ W.hK₂B₂ W.hK₃B₁ W.hK₃B₂ h42
        (if h0 : d₃ = 0 then hq3 h0 else Or.inl (h4_F3 (by omega)))
    omega
  by_cases hd3n : d₃ = -1
  · have h43 := h4_F3 hd3n
    by_cases h1le : d₁ ≤ 0
    · exact hF_with_F W.hK13.symm hu13.symm hw13.symm W.hu₃ W.hu₁ W.hw₃ W.hw₁ W.hK₃B₁ W.hK₃B₂ W.hK₁B₁ W.hK₁B₂ h43
        (if h0 : d₁ = 0 then hq1 h0 else Or.inl (h4_F1 (by omega)))
    by_cases h2le : d₂ ≤ 0
    · exact hF_with_F W.hK23.symm hu23.symm hw23.symm W.hu₃ W.hu₂ W.hw₃ W.hw₂ W.hK₃B₁ W.hK₃B₂ W.hK₂B₁ W.hK₂B₂ h43
        (if h0 : d₂ = 0 then hq2 h0 else Or.inl (h4_F2 (by omega)))
    omega
  -- Case 4: ALL FIVE deficits are `0`! `B₁(2) + B₂(2) + K₁(1) = 5` (or `F₁(4) + B₁(2) - 1 = 5`)!
  have h2B1 := (hB1_tight W hz_n h12 h13 h23 h31 h32 (by dsimp only [b₁] at hb1m2 hb1n hsum ⊢; omega)).1
  have h2B2 : 2 ≤ (goodSet G ∩ W.B₂).card := (hB1_tight W.swap hz_n h12 h13 h23 h32 h31 (by dsimp only [WMDecompG.swap, b₂] at hb2m2 hb2n hsum ⊢; omega)).1
  rcases hq1 (by omega) with h41 | h1K1
  · have := hover1 (hBK_inter W.B₁ W.K₁ W.u₁ W.w₁ W.hK₁B₁ (fun h => Finset.disjoint_left.1 W.hB12 h W.hw₁)) h2B1 h41; omega
  · have hd1 : Disjoint (goodSet G ∩ W.B₁) (goodSet G ∩ W.B₂) :=
      Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 W.hB12 (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2
    have hd2 : Disjoint ((goodSet G ∩ W.B₁) ∪ (goodSet G ∩ W.B₂)) (goodSet G ∩ W.K₁) :=
      Finset.disjoint_union_left.2
        ⟨Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 W.hK₁B₁ (Finset.mem_inter.1 hx2).2 (Finset.mem_inter.1 hx1).2,
         Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 W.hK₁B₂ (Finset.mem_inter.1 hx2).2 (Finset.mem_inter.1 hx1).2⟩
    have hle : ((goodSet G ∩ W.B₁) ∪ (goodSet G ∩ W.B₂) ∪ (goodSet G ∩ W.K₁)).card ≤ (goodSet G).card :=
      Finset.card_le_card (Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left)
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle
    omega


/-! ### Subcase A, Type II (`3 ≤ W.B₁.card` and `W.B₂.card = 1`) -/

set_option maxHeartbeats 800000 in
lemma t2_path {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    {z c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃)
    (hzn : G.neighborFinset z = {c₁, c₂, c₃}) (h12' : c₁ ≠ c₂) (h13' : c₁ ≠ c₃) (h23' : c₂ ≠ c₃)
    (h31' : 3 ≤ R.B₁.card) (hB2' : R.B₂.card = 1) :
    ∃ (r_uw : G.Walk R.u₁ R.w₁) (r_ua : G.Walk R.u₁ c₁) (r_wa : G.Walk R.w₁ c₁),
      r_uw.IsPath ∧ z ∈ r_uw.support ∧ (∀ x ∈ r_uw.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.u₁ ∨ x = R.w₁) ∧
      r_ua.IsPath ∧ (∀ x ∈ r_ua.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.u₁ ∨ x = c₁) ∧ 2 ≤ r_ua.length ∧
      r_wa.IsPath ∧ (∀ x ∈ r_wa.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.w₁ ∨ x = c₁) ∧ 2 ≤ r_wa.length := by
  obtain ⟨_, hw12', hw23', _, _, _, _, hw_nB1s', hz_nB1s', hDK₁', hDK₂', hDK₃', _, _, _⟩ :=
    branch_edge_count_type2 R hzn h12' h13' h23' h31' hB2'
  have hcz1 : G.Adj c₁ z := ((SimpleGraph.mem_neighborFinset G z c₁).1 (hzn.symm ▸ by simp)).symm
  have hcz2 : G.Adj c₂ z := ((SimpleGraph.mem_neighborFinset G z c₂).1 (hzn.symm ▸ by simp)).symm
  have hcz3 : G.Adj c₃ z := ((SimpleGraph.mem_neighborFinset G z c₃).1 (hzn.symm ▸ by simp)).symm
  have hR1_2 : IsTwoConnectedSet G R.B₁ := (R.hB₁_shape.resolve_left fun h => by omega).1
  have hu1z : R.u₁ ≠ z := (not_mem_of_eq_mem R.hzB₁ R.hu₁).symm
  have hw1z : R.w₁ ≠ z := (not_mem_of_eq_mem R.hzB₂ R.hw₁).symm
  obtain ⟨rB1, hrB1p, hrB1i⟩ := path_in_B hR1_2 R.hu₁ R.hu₂
  obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₂) R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
  obtain ⟨q3w, hq3wp, hq3wi⟩ := dropUntil_a_rev_in (fun h => Finset.disjoint_left.1 R.hK₃B₁ h R.hu₃) R.hK₃_a R.hp₃_path R.ha₃_p₃ R.hp₃_in
  let q3wc : G.Walk R.w₁ c₃ := q3w.copy (hw12'.trans hw23').symm rfl
  have hq3wcp : q3wc.IsPath := by rw [Walk.isPath_def]; simp only [q3wc, Walk.support_copy]; exact hq3wp.support_nodup
  have hq3wci : ∀ x ∈ q3wc.support, x = R.w₁ ∨ x ∈ R.K₃ := fun x hx => by
    simp only [q3wc, Walk.support_copy] at hx; rcases hq3wi x hx with h | h <;> [exact Or.inl ((hw12'.trans hw23') ▸ h); exact Or.inr h]
  let pA : G.Walk R.u₁ z := rB1.append (q2u.append (.cons hcz2 .nil))
  let pB : G.Walk R.w₁ z := q3wc.append (.cons hcz3 .nil)
  have hq2z : (q2u.append (.cons hcz2 .nil)).IsPath := isPath_append_of_inter hq2up
    (by rw [Walk.isPath_def]; simp [G.ne_of_adj hcz2]) fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with hxc | hxz
      · exact hxc
      · rcases hq2ui x hx1 with h | h <;> [exact ((not_mem_of_eq_mem R.hzB₁ R.hu₂) (hxz.symm.trans h)).elim; exact (R.hzK₂ (mem_of_eq_mem hxz.symm h)).elim]
  have hpAp : pA.IsPath := isPath_append_of_inter hrB1p hq2z fun x hx1 hx2 => by
    have hB1 := hrB1i x hx1
    rcases (mem_support_append_iff q2u _ x).1 hx2 with h1 | h2
    · rcases hq2ui x h1 with h | h <;> [exact h; exact (Finset.disjoint_left.1 R.hK₂B₁ h hB1).elim]
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h | h <;> [exact (Finset.disjoint_left.1 R.hK₂B₁ (mem_of_eq_mem h R.hK₂_a) hB1).elim; exact (R.hzB₁ (mem_of_eq_mem h.symm hB1)).elim]
  have hpBp : pB.IsPath := isPath_append_of_inter hq3wcp (by rw [Walk.isPath_def]; simp [G.ne_of_adj hcz3])
    fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with hxc | hxz
      · exact hxc
      · rcases hq3wci x hx1 with h | h <;> [exact (hw1z (h.symm.trans hxz)).elim; exact (R.hzK₃ (mem_of_eq_mem hxz.symm h)).elim]
  have hpAi : ∀ x ∈ pA.support, x ∈ R.B₁ ∨ x ∈ R.K₂ ∨ x = z := fun x hx => by
    rcases (mem_support_append_iff rB1 _ x).1 hx with h1 | h2
    · exact Or.inl (hrB1i x h1)
    · rcases (mem_support_append_iff q2u _ x).1 h2 with h2' | h2'
      · rcases hq2ui x h2' with rfl | hK2 <;> [exact Or.inl R.hu₂; exact Or.inr (Or.inl hK2)]
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2'
        rcases h2' with rfl | rfl <;> [exact Or.inr (Or.inl R.hK₂_a); exact Or.inr (Or.inr rfl)]
  have hpBi : ∀ x ∈ pB.support, x = R.w₁ ∨ x ∈ R.K₃ ∨ x = z := fun x hx => by
    rcases (mem_support_append_iff q3wc _ x).1 hx with h1 | h2
    · rcases hq3wci x h1 with rfl | hK3 <;> [exact Or.inl rfl; exact Or.inr (Or.inl hK3)]
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> [exact Or.inr (Or.inl R.hK₃_a); exact Or.inr (Or.inr rfl)]
  have hnot_A : ∀ x ∈ pA.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.u₁ := fun x hx hxF => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
    rcases hpAi x hx with h1 | h1 | h1 <;> rcases hxF with h2 | h2 | h2
    · exact (Finset.disjoint_left.1 R.hK₁B₁ h2 h1).elim
    · exact h2
    · exact (Finset.disjoint_left.1 R.hB12 h1 (mem_of_eq_mem h2 R.hw₁)).elim
    · exact (Finset.disjoint_left.1 R.hK12 h2 h1).elim
    · exact (Finset.disjoint_left.1 R.hK₂B₁ h1 (mem_of_eq_mem h2 R.hu₁)).elim
    · exact (Finset.disjoint_left.1 R.hK₂B₂ h1 (mem_of_eq_mem h2 R.hw₁)).elim
    · exact (R.hzK₁ (mem_of_eq_mem h1.symm h2)).elim
    · exact (hu1z (h2.symm.trans h1)).elim
    · exact (hw1z (h2.symm.trans h1)).elim
  have hnot_B : ∀ x ∈ pB.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.w₁ := fun x hx hxF => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
    rcases hpBi x hx with h1 | h1 | h1 <;> rcases hxF with h2 | h2 | h2
    · exact (Finset.disjoint_left.1 R.hK₁B₂ h2 (mem_of_eq_mem h1 R.hw₁)).elim
    · exact (Finset.disjoint_left.1 R.hB12 (mem_of_eq_mem h2 R.hu₁) (mem_of_eq_mem h1 R.hw₁)).elim
    · exact h2
    · exact (Finset.disjoint_left.1 R.hK13 h2 h1).elim
    · exact (Finset.disjoint_left.1 R.hK₃B₁ h1 (mem_of_eq_mem h2 R.hu₁)).elim
    · exact (Finset.disjoint_left.1 R.hK₃B₂ h1 (mem_of_eq_mem h2 R.hw₁)).elim
    · exact (R.hzK₁ (mem_of_eq_mem h1.symm h2)).elim
    · exact (hu1z (h2.symm.trans h1)).elim
    · exact (hw1z (h2.symm.trans h1)).elim
  refine ⟨pA.append pB.reverse, pA.append (.cons hcz1.symm .nil), pB.append (.cons hcz1.symm .nil),
    isPath_append_of_inter hpAp hpBp.reverse fun x hx1 hx2 => by
      rw [Walk.support_reverse, List.mem_reverse] at hx2
      rcases hpAi x hx1 with h1 | h1 | h1 <;> rcases hpBi x hx2 with h2 | h2 | h2
      · exact (Finset.disjoint_left.1 R.hB12 h1 (mem_of_eq_mem h2 R.hw₁)).elim
      · exact (Finset.disjoint_left.1 R.hK₃B₁ h2 h1).elim
      · exact (R.hzB₁ (mem_of_eq_mem h2.symm h1)).elim
      · exact (Finset.disjoint_left.1 R.hK₂B₂ h1 (mem_of_eq_mem h2 R.hw₁)).elim
      · exact (Finset.disjoint_left.1 R.hK23 h1 h2).elim
      · exact (R.hzK₂ (mem_of_eq_mem h2.symm h1)).elim
      · exact (hw1z (h2.symm.trans h1)).elim
      · exact (R.hzK₃ (mem_of_eq_mem h1.symm h2)).elim
      · exact h1,
    (mem_support_append_iff pA pB.reverse z).2 (Or.inl (Walk.end_mem_support pA)),
    fun x hx hxF => by
      rcases (mem_support_append_iff pA pB.reverse x).1 hx with h1 | h2
      · exact Or.inl (hnot_A x h1 hxF)
      · rw [Walk.support_reverse, List.mem_reverse] at h2; exact Or.inr (hnot_B x h2 hxF),
    isPath_append_of_inter hpAp (by rw [Walk.isPath_def]; simp [G.ne_of_adj hcz1.symm]) fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with hxz | hxc; · exact hxz
      rcases hpAi x hx1 with h1 | h1 | h1
      · exact (Finset.disjoint_left.1 R.hK₁B₁ (mem_of_eq_mem hxc R.hK₁_a) h1).elim
      · exact (Finset.disjoint_left.1 R.hK12 (mem_of_eq_mem hxc R.hK₁_a) h1).elim
      · exact (R.hzK₁ (mem_of_eq_mem (h1.symm.trans hxc) R.hK₁_a)).elim,
    fun x hx hxF => by
      rcases (mem_support_append_iff pA _ x).1 hx with h1 | h2
      · exact Or.inl (hnot_A x h1 hxF)
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
          rcases hxF with hK | hu | hw <;> [exact (R.hzK₁ (mem_of_eq_mem h.symm hK)).elim; exact (hu1z (hu.symm.trans h)).elim; exact (hw1z (hw.symm.trans h)).elim]
        · exact Or.inr h,
    two_le_length_of_mem_interior (pA.append (.cons hcz1.symm .nil)) ((mem_support_append_iff pA _ z).2 (Or.inl (Walk.end_mem_support pA))) hu1z.symm (not_mem_of_eq_mem R.hzK₁ R.hK₁_a),
    isPath_append_of_inter hpBp (by rw [Walk.isPath_def]; simp [G.ne_of_adj hcz1.symm]) fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hx2 with hxz | hxc; · exact hxz
      rcases hpBi x hx1 with h1 | h1 | h1
      · exact (Finset.disjoint_left.1 R.hK₁B₂ (mem_of_eq_mem hxc R.hK₁_a) (mem_of_eq_mem h1 R.hw₁)).elim
      · exact (Finset.disjoint_left.1 R.hK13 (mem_of_eq_mem hxc R.hK₁_a) h1).elim
      · exact (R.hzK₁ (mem_of_eq_mem (h1.symm.trans hxc) R.hK₁_a)).elim,
    fun x hx hxF => by
      rcases (mem_support_append_iff pB _ x).1 hx with h1 | h2
      · exact Or.inl (hnot_B x h1 hxF)
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with h | h
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
          rcases hxF with hK | hu | hw <;> [exact (R.hzK₁ (mem_of_eq_mem h.symm hK)).elim; exact (hu1z (hu.symm.trans h)).elim; exact (hw1z (hw.symm.trans h)).elim]
        · exact Or.inr h,
    two_le_length_of_mem_interior (pB.append (.cons hcz1.symm .nil)) ((mem_support_append_iff pB _ z).2 (Or.inl (Walk.end_mem_support pB))) hw1z.symm (not_mem_of_eq_mem R.hzK₁ R.hK₁_a)⟩

set_option maxHeartbeats 800000 in
lemma t2_S0_d0 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n) (hlt : Fintype.card V ≤ n)
    {z c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃)
    (hzn : G.neighborFinset z = {c₁, c₂, c₃}) (h12' : c₁ ≠ c₂) (h13' : c₁ ≠ c₃) (h23' : c₂ ≠ c₃)
    (h31' : 3 ≤ R.B₁.card) (hB2' : R.B₂.card = 1) (hns : ¬ G.Adj R.u₁ R.w₁)
    (heS0 : (edgesIn G ((Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z})) ∪ R.B₁ ∪ {R.w₁})).card =
      2 * (R.B₁ ∪ (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z}))).card - 1) :
    2 ≤ (goodSet G ∩ ((R.B₁ ∪ (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z}))).erase R.u₁)).card := by
  obtain ⟨_, hw12', hw23', _, _, _, _, hw_nB1s', hz_nB1s', hDK₁', hDK₂', hDK₃', _, hcvR, _⟩ :=
    branch_edge_count_type2 R hzn h12' h13' h23' h31' hB2'
  let D' := Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z})
  let B1s' := R.B₁ ∪ D'
  let S0' := B1s' ∪ {R.w₁}
  have hS0'_eq : D' ∪ R.B₁ ∪ {R.w₁} = S0' := by rw [Finset.union_comm D' R.B₁]
  rw [hS0'_eq] at heS0
  have hS0'_c : S0'.card = B1s'.card + 1 := by
    rw [show S0' = B1s' ∪ {R.w₁} from rfl, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hw_nB1s'), Finset.card_singleton]
  have hB1s'_3 : 3 ≤ B1s'.card := h31'.trans (Finset.card_le_card Finset.subset_union_left)
  have hcvR' : B1s'.card + R.K₁.card + R.K₂.card + R.K₃.card + 2 = Fintype.card V := hcvR
  have hS0'_lt : S0'.card < n := by
    have := Finset.card_pos.2 ⟨c₁, R.hK₁_a⟩
    have := Finset.card_pos.2 ⟨c₂, R.hK₂_a⟩
    have := Finset.card_pos.2 ⟨c₃, R.hK₃_a⟩
    omega
  have hr_int : ∀ x ∈ R.p₁.support, x ∈ S0' → x = R.u₁ ∨ x = R.w₁ := fun x hx hxS => by
    rcases R.hp₁_in x hx with h | h | hK1
    · exact Or.inl h
    · exact Or.inr h
    · exfalso; rcases Finset.mem_union.1 hxS with hB | hW
      · exact Finset.disjoint_left.1 hDK₁' hB hK1
      · exact Finset.disjoint_left.1 R.hK₁B₂ hK1 (mem_of_eq_mem (Finset.mem_singleton.1 hW) R.hw₁)
  have heS0' : (edgesIn G S0').card = 2 * S0'.card - 3 := by
    change (edgesIn G S0').card = 2 * B1s'.card - 1 at heS0; omega
  have h2 := two_good_in_set_nonadj ih hS0'_lt (by omega)
    (Finset.mem_union_left _ (Finset.mem_union_left _ R.hu₁))
    (Finset.mem_union_right _ (Finset.mem_singleton_self _))
    (not_mem_of_eq_mem hw_nB1s' (Finset.mem_union_left _ R.hu₁)).symm hns
    heS0' R.p₁ R.hp₁_path hr_int
  have heq_set : S0' \ {R.u₁, R.w₁} = B1s'.erase R.u₁ := by
    ext x; simp only [S0', Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase, not_or]
    exact ⟨fun ⟨hx, hxu, hxw⟩ => ⟨hxu, hx.resolve_right hxw⟩,
           fun ⟨hxu, hxB⟩ => ⟨Or.inl hxB, hxu, not_mem_of_eq_mem hw_nB1s' hxB |>.symm⟩⟩
  rwa [heq_set] at h2

set_option maxHeartbeats 800000 in
lemma t2_branch_d0 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n)
    {z c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃)
    (hzn : G.neighborFinset z = {c₁, c₂, c₃}) (h12' : c₁ ≠ c₂) (h13' : c₁ ≠ c₃) (h23' : c₂ ≠ c₃)
    (h31' : 3 ≤ R.B₁.card) (hB2' : R.B₂.card = 1)
    (heF : (edgesIn G (R.K₁ ∪ {R.u₁, R.w₁})).card = 2 * R.K₁.card + 1) :
    4 ≤ (goodSet G ∩ (R.K₁ ∪ {R.u₁, R.w₁})).card ∨ 1 ≤ (goodSet G ∩ R.K₁).card := by
  let hpath_type2 := @t2_path V _ _ G _ z
  obtain ⟨_, _, _, _, _, _, _, hw_nB1s', _, _, _, _, _, hcvR, _⟩ :=
    branch_edge_count_type2 R hzn h12' h13' h23' h31' hB2'
  obtain ⟨r_uw, r_ua, r_wa, hruw, hzr, hruwi, hrua, hruai, hrual, hrwa, hrwai, hrwal⟩ :=
    hpath_type2 R hzn h12' h13' h23' h31' hB2'
  have hcz1 : G.Adj c₁ z := ((SimpleGraph.mem_neighborFinset G z c₁).1 (hzn.symm ▸ by simp)).symm
  have huw : R.u₁ ≠ R.w₁ := (not_mem_of_eq_mem hw_nB1s' (Finset.mem_union_left _ R.hu₁)).symm
  have huz : R.u₁ ≠ z := (not_mem_of_eq_mem R.hzB₁ R.hu₁).symm
  have hwz : R.w₁ ≠ z := (not_mem_of_eq_mem R.hzB₂ R.hw₁).symm
  have huK1 : R.u₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₁
  have hwK1 : R.w₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₂ h R.hw₁
  have hltK : R.K₁.card + 3 < n := by
    have := Finset.card_pos.2 ⟨c₂, R.hK₂_a⟩; have := Finset.card_pos.2 ⟨c₃, R.hK₃_a⟩; omega
  exact branch_good_ge_one_d0 ih.1 h3 huw huz hwz huK1 hwK1 R.hzK₁ R.hK₁_a hcz1 hltK R.hbound₁ heF
    r_uw hruw hruwi hzr r_ua hrua hruai hrual r_wa hrwa hrwai hrwal

set_option maxHeartbeats 1600000 in
lemma t2_good_w_any {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : IsThreeConnected G)
    {z a₁ a₂ a₃ : V} (hz_n : G.neighborFinset z = {a₁, a₂, a₃})
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (W : WMDecompG G z a₁ a₂ a₃) (h31 : 3 ≤ W.B₁.card) (hB2 : W.B₂.card = 1) :
    (∃ x ∈ W.B₁ ∪ (Finset.univ \ (W.B₁ ∪ {W.w₁} ∪ W.K₁ ∪ W.K₂ ∪ W.K₃ ∪ {z})), G.Adj W.w₁ x) →
    IsGoodVertex G W.w₁ := by
  have haz1 : G.Adj a₁ z := ((SimpleGraph.mem_neighborFinset G z a₁).1 (hz_n.symm ▸ by simp)).symm
  have haz2 : G.Adj a₂ z := ((SimpleGraph.mem_neighborFinset G z a₂).1 (hz_n.symm ▸ by simp)).symm
  have haz3 : G.Adj a₃ z := ((SimpleGraph.mem_neighborFinset G z a₃).1 (hz_n.symm ▸ by simp)).symm
  obtain ⟨_, hw12, hw23, hu12, hu13, hu23, hBD, hw_nB1s, hz_nB1s, hDK₁, hDK₂, hDK₃, hbound_B1s, _, _⟩ :=
    branch_edge_count_type2 W hz_n h12 h13 h23 h31 hB2
  let D : Finset V := Finset.univ \ (W.B₁ ∪ {W.w₁} ∪ W.K₁ ∪ W.K₂ ∪ W.K₃ ∪ {z})
  let B1s : Finset V := W.B₁ ∪ D
  have hB1_2 : IsTwoConnectedSet G W.B₁ := (W.hB₁_shape.resolve_left fun h => by omega).1
  intro ⟨x, hxB1s, hwx⟩
  -- Obtain `t₁ ∈ K₁` adj to `w₁` on `q₁ : u₁ → c₁`, `t₂ ∈ K₂` adj to `w₁` on `q₂ : u₂ → c₂`,
  -- `t₃ ∈ K₃` adj to `w₁` on `q₃ : u₃ → c₃`!
  have hq_hit : ∀ {c₁' c₂' c₃' : V} (R : WMDecompG G z c₁' c₂' c₃'),
      R.B₂.card = 1 → R.w₁ = W.w₁ →
      ∃ t ∈ R.K₁, G.Adj W.w₁ t ∧ ∃ q : G.Walk R.u₁ c₁', q.IsPath ∧ t ∈ q.support ∧ (∀ y ∈ q.support, y = R.u₁ ∨ y ∈ R.K₁) := by
    intro c₁' c₂' c₃' R hB2' hwR
    have h := (path_in_branch_hitting_neighbor h3 (disjoint_ne R.hB12 R.hu₁ R.hw₁)
      (not_mem_of_eq_mem R.hzB₁ R.hu₁).symm (not_mem_of_eq_mem R.hzB₂ R.hw₁).symm
      (fun hm => Finset.disjoint_left.1 R.hK₁B₁ hm R.hu₁) (fun hm => Finset.disjoint_left.1 R.hK₁B₂ hm R.hw₁)
      R.hzK₁ R.hK₁_a R.hbound₁ R.hp₁_path R.ha₁_p₁ R.hp₁_in).1
    rcases h with ⟨t, htK, hwt, q, hqp, htq, hqi⟩
    exact ⟨t, htK, hwR ▸ hwt, q, hqp, htq, hqi⟩
  obtain ⟨t₁, ht1K, hwt1, q₁, hq1p, ht1q, hq1i⟩ := hq_hit W hB2 rfl
  obtain ⟨t₂, ht2K, hwt2, q₂, hq2p, ht2q, hq2i⟩ := hq_hit W.rot hB2 hw12.symm
  obtain ⟨t₃, ht3K, hwt3, q₃, hq3p, ht3q, hq3i⟩ := hq_hit W.rot.rot hB2 (hw12.trans hw23).symm
  -- Helper: given a simple path `r : u_i → u_j` inside `B1s` passing through `x`, close via `q_i, a_i - z - a_j, q_j`!
  have hclose_w : ∀ {ci cj ui uj ti tj : V} {Ki Kj : Finset V}
      (qi : G.Walk ui ci) (qj : G.Walk uj cj) (r : G.Walk ui uj),
      ui ≠ uj → ci ≠ cj → Disjoint Ki Kj →
      Disjoint B1s Ki → Disjoint B1s Kj → z ∉ Ki → z ∉ Kj → W.w₁ ∉ Ki → W.w₁ ∉ Kj →
      ci ∈ Ki → cj ∈ Kj → ti ∈ Ki → tj ∈ Kj →
      G.Adj ci z → G.Adj cj z → G.Adj W.w₁ ti → G.Adj W.w₁ tj →
      qi.IsPath → ti ∈ qi.support → (∀ y ∈ qi.support, y = ui ∨ y ∈ Ki) →
      qj.IsPath → tj ∈ qj.support → (∀ y ∈ qj.support, y = uj ∨ y ∈ Kj) →
      r.IsPath → x ∈ r.support → (∀ y ∈ r.support, y ∈ B1s) →
      IsGoodVertex G W.w₁ := by
    intro ci cj ui uj ti tj Ki Kj qi qj r huij hcij hKij hDKi hDKj hzKi hzKj hwKi hwKj
      hci hcj hti htj hciz hcjz hwti hwtj hqip htiq hqii hqjp htjq hqji hrp hxr hri
    have hmid : (Walk.cons hciz (Walk.cons hcjz.symm qj.reverse) : G.Walk ci uj).IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, by rw [Walk.support_reverse]; exact List.nodup_reverse.2 hqjp.support_nodup⟩
      · simp only [List.mem_cons, Walk.support_reverse, List.mem_reverse, not_or]
        exact ⟨G.ne_of_adj hciz, fun hm => by
          rcases hqji ci hm with h | h
          · exact Finset.disjoint_left.1 hDKi (mem_of_eq_mem h (hri uj (Walk.end_mem_support r))) hci
          · exact Finset.disjoint_left.1 hKij hci h⟩
      · rw [Walk.support_reverse, List.mem_reverse]; intro hm
        rcases hqji z hm with h | h <;> [exact hz_nB1s (mem_of_eq_mem h (hri uj (Walk.end_mem_support r))); exact hzKj h]
    let back : G.Walk ui uj := qi.append (.cons hciz (.cons hcjz.symm qj.reverse))
    have hbackp : back.IsPath := isPath_append_of_inter hqip hmid fun y hy1 hy2 => by
      simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hy2
      rcases hqii y hy1 with hyu | hKi <;> rcases hy2 with hyc | hyz | hj'
      · exact (Finset.disjoint_left.1 hDKi (mem_of_eq_mem (hyc.symm.trans hyu) (hri ui (Walk.start_mem_support r))) hci).elim
      · exact (hz_nB1s (mem_of_eq_mem (hyz.symm.trans hyu) (hri ui (Walk.start_mem_support r)))).elim
      · rcases hqji y hj' with hyu2 | hKj
        · exact (huij (hyu.symm.trans hyu2)).elim
        · exact (Finset.disjoint_left.1 hDKj (mem_of_eq_mem hyu (hri ui (Walk.start_mem_support r))) hKj).elim
      · exact hyc
      · exact (hzKi (mem_of_eq_mem hyz.symm hKi)).elim
      · rcases hqji y hj' with hyu2 | hKj
        · exact (Finset.disjoint_left.1 hDKi (mem_of_eq_mem hyu2 (hri uj (Walk.end_mem_support r))) hKi).elim
        · exact (Finset.disjoint_left.1 hKij hKi hKj).elim
    have hcyc : (r.append back.reverse).IsCycle := isCycle_append_of_inter hrp hbackp.reverse huij
      (by have hl : 2 ≤ back.length := by
            simp only [back, Walk.length_append, Walk.length_cons, Walk.length_reverse]; omega
          have hrl : 1 ≤ r.length := by
            by_contra h0; push Not at h0; exact huij (Walk.eq_of_length_eq_zero (by omega : r.length = 0))
          simp only [Walk.length_reverse]; omega)
      fun y hy1 hy2 => by
        rw [Walk.support_reverse, List.mem_reverse] at hy2
        have hB := hri y hy1
        rcases (mem_support_append_iff qi _ y).1 hy2 with h1 | h2
        · rcases hqii y h1 with h | h <;> [exact Or.inl h; exact (Finset.disjoint_left.1 hDKi hB h).elim]
        · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2
          rcases h2 with h | h | h2'
          · exact (Finset.disjoint_left.1 hDKi hB (mem_of_eq_mem h hci)).elim
          · exact (hz_nB1s (mem_of_eq_mem h.symm hB)).elim
          · rcases hqji y h2' with h | h <;> [exact Or.inr h; exact (Finset.disjoint_left.1 hDKj hB h).elim]
    have hw_not : W.w₁ ∉ (r.append back.reverse).support := by
      rw [mem_support_append_iff]; rintro (h1 | h2)
      · exact hw_nB1s (hri W.w₁ h1)
      · rw [Walk.support_reverse, List.mem_reverse] at h2
        rcases (mem_support_append_iff qi _ W.w₁).1 h2 with h2' | h2'
        · rcases hqii W.w₁ h2' with h | h <;> [exact hw_nB1s (mem_of_eq_mem h (hri ui (Walk.start_mem_support r))); exact hwKi h]
        · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2'
          rcases h2' with h | h | h2''
          · exact hwKi (mem_of_eq_mem h hci)
          · exact (not_mem_of_eq_mem W.hzB₂ W.hw₁).symm h
          · rcases hqji W.w₁ h2'' with h | h
            · exact hw_nB1s (mem_of_eq_mem h (hri uj (Walk.end_mem_support r)))
            · exact hwKj h
    exact isGoodVertex_of_three_subset hcyc hw_not
      (disjoint_ne hDKi hxB1s hti) (disjoint_ne hDKj hxB1s htj) (disjoint_ne hKij hti htj)
      ⟨(mem_support_append_iff r back.reverse x).2 (Or.inl hxr), hwx⟩
      ⟨(mem_support_append_iff r back.reverse ti).2 (Or.inr (by rw [Walk.support_reverse, List.mem_reverse]; exact (mem_support_append_iff qi _ ti).2 (Or.inl htiq))), hwti⟩
      ⟨(mem_support_append_iff r back.reverse tj).2 (Or.inr (by rw [Walk.support_reverse, List.mem_reverse]; exact (mem_support_append_iff qi _ tj).2 (Or.inr (by simp [htjq])))), hwtj⟩
  by_cases hxB1 : x ∈ W.B₁
  · by_cases hxu1 : x = W.u₁
    · obtain ⟨r, hrp, hu1r, hri⟩ := path_through_vertex_of_two_connected_set hB1_2 W.hu₂ W.hu₃ W.hu₁ hu23 hu12.symm hu13.symm
      exact hclose_w q₂ q₃ r hu23 h23 W.hK23 hDK₂ hDK₃ W.hzK₂ W.hzK₃ (fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁) W.hK₂_a W.hK₃_a ht2K ht3K haz2 haz3 hwt2 hwt3
        hq2p ht2q hq2i hq3p ht3q hq3i hrp (hxu1 ▸ hu1r) (fun y hy => Finset.mem_union_left _ (hri y hy))
    by_cases hxu2 : x = W.u₂
    · obtain ⟨r, hrp, hxu, hri⟩ := path_through_vertex_of_two_connected_set hB1_2 W.hu₁ W.hu₃ W.hu₂ hu13 hu12 hu23.symm
      exact hclose_w q₁ q₃ r hu13 h13 W.hK13 hDK₁ hDK₃ W.hzK₁ W.hzK₃ (fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁) W.hK₁_a W.hK₃_a ht1K ht3K haz1 haz3 hwt1 hwt3
        hq1p ht1q hq1i hq3p ht3q hq3i hrp (hxu2 ▸ hxu) (fun y hy => Finset.mem_union_left _ (hri y hy))
    · obtain ⟨r, hrp, hxr, hri⟩ := path_through_vertex_of_two_connected_set hB1_2 W.hu₁ W.hu₂ hxB1 hu12 (Ne.symm hxu1) (Ne.symm hxu2)
      exact hclose_w q₁ q₂ r hu12 h12 W.hK12 hDK₁ hDK₂ W.hzK₁ W.hzK₂ (fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁) W.hK₁_a W.hK₂_a ht1K ht2K haz1 haz2 hwt1 hwt2
        hq1p ht1q hq1i hq2p ht2q hq2i hrp hxr (fun y hy => Finset.mem_union_left _ (hri y hy))
  · -- `x ∈ D`: apply `two_paths_from_D_to_B1` to hit two distinct `t1, t2 ∈ {u₁, u₂, u₃}`!
    have hxD : x ∈ D := (Finset.mem_union.1 hxB1s).resolve_left hxB1
    obtain ⟨v1, hv1, v2, hv2, hv12, p1, p2, hp1p, hp2p, hp1s, hp2s, _, _, hp12⟩ :=
      two_paths_from_D_to_B1 h3 hu12 hu13 hu23 W.hu₁ W.hu₂ W.hu₃ hBD hw_nB1s hxD hbound_B1s
    have hpair : ∀ {ci cj ui uj ti tj : V} {Ki Kj : Finset V}
        (qi : G.Walk ui ci) (qj : G.Walk uj cj),
        ui ∈ ({W.u₁, W.u₂, W.u₃} : Finset V) → uj ∈ ({W.u₁, W.u₂, W.u₃} : Finset V) →
        ui ≠ uj → ci ≠ cj → Disjoint Ki Kj → Disjoint B1s Ki → Disjoint B1s Kj →
        z ∉ Ki → z ∉ Kj → W.w₁ ∉ Ki → W.w₁ ∉ Kj → ci ∈ Ki → cj ∈ Kj → ti ∈ Ki → tj ∈ Kj →
        G.Adj ci z → G.Adj cj z → G.Adj W.w₁ ti → G.Adj W.w₁ tj →
        qi.IsPath → ti ∈ qi.support → (∀ y ∈ qi.support, y = ui ∨ y ∈ Ki) →
        qj.IsPath → tj ∈ qj.support → (∀ y ∈ qj.support, y = uj ∨ y ∈ Kj) →
        v1 = ui → v2 = uj → IsGoodVertex G W.w₁ := by
      intro ci cj ui uj ti tj Ki Kj qi qj _ _ huij hcij hKij hDKi hDKj hzKi hzKj hwKi hwKj
        hci hcj hti htj hciz hcjz hwti hwtj hqip htiq hqii hqjp htjq hqji hv1e hv2e
      let r : G.Walk ui uj := (p1.copy rfl hv1e).reverse.append (p2.copy rfl hv2e)
      have hrp : r.IsPath := isPath_append_of_inter
        (by rw [Walk.isPath_def, Walk.support_reverse, List.nodup_reverse, Walk.support_copy]; exact hp1p.support_nodup)
        (by rw [Walk.isPath_def, Walk.support_copy]; exact hp2p.support_nodup)
        fun y hy1 hy2 => by
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hy1
          rw [Walk.support_copy] at hy2
          exact hp12 y hy1 hy2
      exact hclose_w qi qj r huij hcij hKij hDKi hDKj hzKi hzKj hwKi hwKj hci hcj hti htj hciz hcjz hwti hwtj
        hqip htiq hqii hqjp htjq hqji hrp
        ((mem_support_append_iff _ _ x).2 (Or.inr (by rw [Walk.support_copy]; exact Walk.start_mem_support p2)))
        (fun y hy => by
          rcases (mem_support_append_iff _ _ y).1 hy with h1 | h2
          · rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at h1; exact hp1s y h1
          · rw [Walk.support_copy] at h2; exact hp2s y h2)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv1 hv2
    rcases hv1 with h1 | h1 | h1 <;> rcases hv2 with h2 | h2 | h2
    · exact (hv12 (h1.trans h2.symm)).elim
    · exact hpair q₁ q₂ (by simp) (by change W.u₂ ∈ _; simp) hu12 h12 W.hK12 hDK₁ hDK₂ W.hzK₁ W.hzK₂ (fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁) W.hK₁_a W.hK₂_a ht1K ht2K haz1 haz2 hwt1 hwt2 hq1p ht1q hq1i hq2p ht2q hq2i h1 h2
    · exact hpair q₁ q₃ (by simp) (by change W.u₃ ∈ _; simp) hu13 h13 W.hK13 hDK₁ hDK₃ W.hzK₁ W.hzK₃ (fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁) W.hK₁_a W.hK₃_a ht1K ht3K haz1 haz3 hwt1 hwt3 hq1p ht1q hq1i hq3p ht3q hq3i h1 h2
    · exact hpair q₂ q₁ (by change W.u₂ ∈ _; simp) (by simp) hu12.symm h12.symm W.hK12.symm hDK₂ hDK₁ W.hzK₂ W.hzK₁ (fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁) W.hK₂_a W.hK₁_a ht2K ht1K haz2 haz1 hwt2 hwt1 hq2p ht2q hq2i hq1p ht1q hq1i h1 h2
    · exact (hv12 (h1.trans h2.symm)).elim
    · exact hpair q₂ q₃ (by change W.u₂ ∈ _; simp) (by change W.u₃ ∈ _; simp) hu23 h23 W.hK23 hDK₂ hDK₃ W.hzK₂ W.hzK₃ (fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁) W.hK₂_a W.hK₃_a ht2K ht3K haz2 haz3 hwt2 hwt3 hq2p ht2q hq2i hq3p ht3q hq3i h1 h2
    · exact hpair q₃ q₁ (by change W.u₃ ∈ _; simp) (by simp) hu13.symm h13.symm W.hK13.symm hDK₃ hDK₁ W.hzK₃ W.hzK₁ (fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁) W.hK₃_a W.hK₁_a ht3K ht1K haz3 haz1 hwt3 hwt1 hq3p ht3q hq3i hq1p ht1q hq1i h1 h2
    · exact hpair q₃ q₂ (by change W.u₃ ∈ _; simp) (by change W.u₂ ∈ _; simp) hu23.symm h23.symm W.hK23.symm hDK₃ hDK₂ W.hzK₃ W.hzK₂ (fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁) W.hK₃_a W.hK₂_a ht3K ht2K haz3 haz2 hwt3 hwt2 hq3p ht3q hq3i hq2p ht2q hq2i h1 h2
    · exact (hv12 (h1.trans h2.symm)).elim

set_option maxHeartbeats 800000 in
lemma t2_branch_d0_s0_K {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n)
    {z c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃)
    (hzn : G.neighborFinset z = {c₁, c₂, c₃}) (h12' : c₁ ≠ c₂) (h13' : c₁ ≠ c₃) (h23' : c₂ ≠ c₃)
    (h31' : 3 ≤ R.B₁.card) (hB2' : R.B₂.card = 1) (hns : ¬ G.Adj R.u₁ R.w₁)
    (heF : (edgesIn G (R.K₁ ∪ {R.u₁, R.w₁})).card = 2 * R.K₁.card + 1) :
    2 ≤ (goodSet G ∩ R.K₁).card := by
  let hpath_type2 := @t2_path V _ _ G _ z
  obtain ⟨_, _, _, _, _, _, _, hw_nB1s', _, _, _, _, _, hcvR, _⟩ :=
    branch_edge_count_type2 R hzn h12' h13' h23' h31' hB2'
  obtain ⟨r_uw, _, _, hruw, _, hruwi, _, _, _, _, _, _⟩ :=
    hpath_type2 R hzn h12' h13' h23' h31' hB2'
  have huw : R.u₁ ≠ R.w₁ := (not_mem_of_eq_mem hw_nB1s' (Finset.mem_union_left _ R.hu₁)).symm
  have huK1 : R.u₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₁
  have hwK1 : R.w₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₂ h R.hw₁
  have hm2 : 2 ≤ R.K₁.card := by
    by_contra hlt2; have hm1 : R.K₁.card = 1 := by have := Finset.card_pos.2 ⟨c₁, R.hK₁_a⟩; omega
    exact hns (branch_d0_m1_adj_uw h3 huK1 hwK1 hm1 R.hK₁_a R.hbound₁ heF)
  have hltK : R.K₁.card + 2 < n := by
    have := Finset.card_pos.2 ⟨c₂, R.hK₂_a⟩; have := Finset.card_pos.2 ⟨c₃, R.hK₃_a⟩; omega
  exact two_good_in_K_of_d0_nonadj ih.1 huw huK1 hwK1 hm2 hltK hns heF r_uw hruw hruwi

set_option maxHeartbeats 2800000 in
lemma t2_branch_d1_s0_K {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n)
    {z c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃)
    (hzn : G.neighborFinset z = {c₁, c₂, c₃}) (h12' : c₁ ≠ c₂) (h13' : c₁ ≠ c₃) (h23' : c₂ ≠ c₃)
    (h31' : 3 ≤ R.B₁.card) (hB2' : R.B₂.card = 1) (hns : ¬ G.Adj R.u₁ R.w₁)
    (heF : (edgesIn G (R.K₁ ∪ {R.u₁, R.w₁})).card = 2 * R.K₁.card)
    (hx : ∃ x ∈ R.B₁ ∪ (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z})), G.Adj R.w₁ x) :
    1 ≤ (goodSet G ∩ R.K₁).card := by
  let hpath_type2 := @t2_path V _ _ G _ z
  rcases hx with ⟨x, hxB1s', hwx⟩
  obtain ⟨_, hw12', hw23', hu12', hu13', hu23', hBD', hw_nB1s', hz_nB1s', hDK₁', hDK₂', hDK₃', hbd', hcvR, _⟩ :=
    branch_edge_count_type2 R hzn h12' h13' h23' h31' hB2'
  obtain ⟨r_uw, r_ua, r_wa, hruw, hzr, hruwi, hrua, hruai, _, hrwa, hrwai, _⟩ :=
    hpath_type2 R hzn h12' h13' h23' h31' hB2'
  have hcz1 : G.Adj c₁ z := ((SimpleGraph.mem_neighborFinset G z c₁).1 (hzn.symm ▸ by simp)).symm
  have hcz2 : G.Adj c₂ z := ((SimpleGraph.mem_neighborFinset G z c₂).1 (hzn.symm ▸ by simp)).symm
  have hcz3 : G.Adj c₃ z := ((SimpleGraph.mem_neighborFinset G z c₃).1 (hzn.symm ▸ by simp)).symm
  have hR1_2 : IsTwoConnectedSet G R.B₁ := (R.hB₁_shape.resolve_left fun h => by omega).1
  have huw : R.u₁ ≠ R.w₁ := (not_mem_of_eq_mem hw_nB1s' (Finset.mem_union_left _ R.hu₁)).symm
  have hu1z : R.u₁ ≠ z := (not_mem_of_eq_mem R.hzB₁ R.hu₁).symm
  have hw1z : R.w₁ ≠ z := (not_mem_of_eq_mem R.hzB₂ R.hw₁).symm
  have huK1 : R.u₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₁
  have hwK1 : R.w₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₂ h R.hw₁
  by_cases hboth : G.Adj R.u₁ c₁ ∧ G.Adj R.w₁ c₁
  · -- `c₁` is good! Find internally disjoint `r₁ : u₁ → w₁` (in `B1s ∪ {w₁}`) and `r₂ : u₁ → w₁` (via `z`)!
    let B1s' := R.B₁ ∪ (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z}))
    have hdisj_paths : ∃ (r1 : G.Walk R.u₁ R.w₁) (r2 : G.Walk R.u₁ R.w₁),
        r1.IsPath ∧ r2.IsPath ∧ z ∈ r2.support ∧
        (∀ y ∈ r1.support, y = R.w₁ ∨ y ∈ B1s') ∧
        (∀ y ∈ r2.support, y ∈ R.B₁ ∨ y ∈ R.K₂ ∨ y ∈ R.K₃ ∨ y = R.w₁ ∨ y = z) ∧
        (∀ y ∈ r1.support, y ∈ r2.support → y = R.u₁ ∨ y = R.w₁) := by
      obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₂) R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
      obtain ⟨q3u, hq3up, hq3ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₃B₂ h R.hw₃) R.hK₃_a R.hp₃_path R.ha₃_p₃ R.hp₃_in
      obtain ⟨q2w, hq2wp, hq2wi⟩ := dropUntil_a_rev_in (fun h => Finset.disjoint_left.1 R.hK₂B₁ h R.hu₂) R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
      obtain ⟨q3w, hq3wp, hq3wi⟩ := dropUntil_a_rev_in (fun h => Finset.disjoint_left.1 R.hK₃B₁ h R.hu₃) R.hK₃_a R.hp₃_path R.ha₃_p₃ R.hp₃_in
      let q2wc : G.Walk R.w₁ c₂ := q2w.copy hw12'.symm rfl
      let q3wc : G.Walk R.w₁ c₃ := q3w.copy (hw12'.trans hw23').symm rfl
      have hq2wcp : q2wc.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq2wp.support_nodup
      have hq3wcp : q3wc.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq3wp.support_nodup
      have hq2wci : ∀ y ∈ q2wc.support, y = R.w₁ ∨ y ∈ R.K₂ := fun y hy => by
        rw [Walk.support_copy] at hy; rcases hq2wi y hy with h | h <;> [exact Or.inl (hw12' ▸ h); exact Or.inr h]
      have hq3wci : ∀ y ∈ q3wc.support, y = R.w₁ ∨ y ∈ R.K₃ := fun y hy => by
        rw [Walk.support_copy] at hy; rcases hq3wi y hy with h | h <;> [exact Or.inl ((hw12'.trans hw23') ▸ h); exact Or.inr h]
      have hmk2 : ∀ {cA cB uA : V} {KA KB : Finset V}
          (m1 : G.Walk R.u₁ x) (m2 : G.Walk R.u₁ uA) (qA : G.Walk uA cA) (qB : G.Walk R.w₁ cB),
          cA ≠ cB → G.Adj cA z → G.Adj cB z → Disjoint KA KB →
          Disjoint B1s' KA → Disjoint B1s' KB → z ∉ KA → z ∉ KB → cA ∈ KA → cB ∈ KB →
          R.w₁ ∉ KA → R.w₁ ∉ KB → uA ∈ R.B₁ →
          (KA ⊆ R.K₂ ∨ KA ⊆ R.K₃) → (KB ⊆ R.K₂ ∨ KB ⊆ R.K₃) →
          m1.IsPath → (∀ y ∈ m1.support, y ∈ B1s') →
          m2.IsPath → (∀ y ∈ m2.support, y ∈ R.B₁) →
          (∀ y ∈ m1.support, y ∈ m2.support → y = R.u₁) →
          qA.IsPath → (∀ y ∈ qA.support, y = uA ∨ y ∈ KA) →
          qB.IsPath → (∀ y ∈ qB.support, y = R.w₁ ∨ y ∈ KB) →
          ∃ (r1 : G.Walk R.u₁ R.w₁) (r2 : G.Walk R.u₁ R.w₁),
            r1.IsPath ∧ r2.IsPath ∧ z ∈ r2.support ∧
            (∀ y ∈ r1.support, y = R.w₁ ∨ y ∈ B1s') ∧
            (∀ y ∈ r2.support, y ∈ R.B₁ ∨ y ∈ R.K₂ ∨ y ∈ R.K₃ ∨ y = R.w₁ ∨ y = z) ∧
            (∀ y ∈ r1.support, y ∈ r2.support → y = R.u₁ ∨ y = R.w₁) := by
        intro cA cB uA KA KB m1 m2 qA qB hcAB hcAz hcBz hKAB hDKA hDKB hzKA hzKB hcAK hcBK hwKA hwKB huAB hKAs hKBs
          hm1p hm1s hm2p hm2s hm12 hqAp hqAi hqBp hqBi
        let r1 : G.Walk R.u₁ R.w₁ := m1.append (.cons hwx.symm .nil)
        let r2_tail : G.Walk cA R.w₁ := .cons hcAz (.cons hcBz.symm qB.reverse)
        have hr2t_p : r2_tail.IsPath := by
          rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, by rw [Walk.support_reverse]; exact List.nodup_reverse.2 hqBp.support_nodup⟩
          · simp only [List.mem_cons, Walk.support_reverse, List.mem_reverse, not_or]
            exact ⟨G.ne_of_adj hcAz, fun hm => by
              rcases hqBi cA hm with h | h
              · exact hwKA (mem_of_eq_mem h.symm hcAK)
              · exact Finset.disjoint_left.1 hKAB hcAK h⟩
          · rw [Walk.support_reverse, List.mem_reverse]; intro hm
            rcases hqBi z hm with h | h <;> [exact hw1z h.symm; exact hzKB h]
        let qA_w : G.Walk uA R.w₁ := qA.append r2_tail
        have hqAw_p : qA_w.IsPath := isPath_append_of_inter hqAp hr2t_p fun y hy1 hy2 => by
          simp only [r2_tail, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hy2
          rcases hqAi y hy1 with hyu | hKA <;> rcases hy2 with hyc | hyz | hB'
          · exact (Finset.disjoint_left.1 hDKA (mem_of_eq_mem (hyc.symm.trans hyu) (Finset.mem_union_left _ huAB)) hcAK).elim
          · exact (hz_nB1s' (mem_of_eq_mem (hyz.symm.trans hyu) (Finset.mem_union_left _ huAB))).elim
          · rcases hqBi y hB' with hyw | hKB
            · exact (hw_nB1s' (mem_of_eq_mem (hyw.symm.trans hyu) (Finset.mem_union_left _ huAB))).elim
            · exact (Finset.disjoint_left.1 hDKB (mem_of_eq_mem hyu (Finset.mem_union_left _ huAB)) hKB).elim
          · exact hyc
          · exact (hzKA (mem_of_eq_mem hyz.symm hKA)).elim
          · rcases hqBi y hB' with hyw | hKB
            · exact (hwKA (mem_of_eq_mem hyw.symm hKA)).elim
            · exact (Finset.disjoint_left.1 hKAB hKA hKB).elim
        let r2 : G.Walk R.u₁ R.w₁ := m2.append qA_w
        refine ⟨r1, r2,
          isPath_append_of_inter hm1p (by rw [Walk.isPath_def]; simp [G.ne_of_adj hwx.symm]) fun y hy1 hy2 => by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy2
            rcases hy2 with h | h <;> [exact h; exact (hw_nB1s' (mem_of_eq_mem h.symm (hm1s y hy1))).elim],
          isPath_append_of_inter hm2p hqAw_p fun y hy1 hy2 => by
            have hB1 := hm2s y hy1
            rcases (mem_support_append_iff qA r2_tail y).1 hy2 with h1 | h2
            · rcases hqAi y h1 with h | h <;> [exact h; exact (Finset.disjoint_left.1 hDKA (Finset.mem_union_left _ hB1) h).elim]
            · simp only [r2_tail, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2
              rcases h2 with h | h | hB'
              · exact (Finset.disjoint_left.1 hDKA (Finset.mem_union_left _ hB1) (mem_of_eq_mem h hcAK)).elim
              · exact (R.hzB₁ (mem_of_eq_mem h.symm hB1)).elim
              · rcases hqBi y hB' with h | h
                · exact (Finset.disjoint_left.1 R.hB12 hB1 (mem_of_eq_mem h R.hw₁)).elim
                · exact (Finset.disjoint_left.1 hDKB (Finset.mem_union_left _ hB1) h).elim,
          (mem_support_append_iff m2 qA_w z).2 (Or.inr ((mem_support_append_iff qA r2_tail z).2 (Or.inr (by simp [r2_tail])))),
          fun y hy => by
            rcases (mem_support_append_iff m1 _ y).1 hy with h1 | h2
            · exact Or.inr (hm1s y h1)
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl <;> [exact Or.inr hxB1s'; exact Or.inl rfl],
          fun y hy => by
            rcases (mem_support_append_iff m2 qA_w y).1 hy with h1 | h2
            · exact Or.inl (hm2s y h1)
            · rcases (mem_support_append_iff qA r2_tail y).1 h2 with h2a | h2b
              · rcases hqAi y h2a with rfl | hKA
                · exact Or.inl huAB
                · rcases hKAs with hs' | hs' <;> [exact Or.inr (Or.inl (hs' hKA)); exact Or.inr (Or.inr (Or.inl (hs' hKA)))]
              · simp only [r2_tail, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2b
                rcases h2b with rfl | rfl | hB'
                · rcases hKAs with hs' | hs' <;> [exact Or.inr (Or.inl (hs' hcAK)); exact Or.inr (Or.inr (Or.inl (hs' hcAK)))]
                · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
                · rcases hqBi y hB' with rfl | hKB
                  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                  · rcases hKBs with hs' | hs' <;> [exact Or.inr (Or.inl (hs' hKB)); exact Or.inr (Or.inr (Or.inl (hs' hKB)))],
          fun y hy1 hy2 => by
            have h1 : y = R.w₁ ∨ y ∈ B1s' := by
              rcases (mem_support_append_iff m1 _ y).1 hy1 with h1' | h1'
              · exact Or.inr (hm1s y h1')
              · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h1'
                rcases h1' with rfl | rfl <;> [exact Or.inr hxB1s'; exact Or.inl rfl]
            rcases h1 with rfl | hyB
            · exact Or.inr rfl
            · rcases (mem_support_append_iff m2 qA_w y).1 hy2 with h2a | h2b
              · have h1m : y ∈ m1.support := by
                  rcases (mem_support_append_iff m1 _ y).1 hy1 with h | h
                  · exact h
                  · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with h | h <;> [exact h ▸ Walk.end_mem_support m1; exact (hw_nB1s' (mem_of_eq_mem h.symm hyB)).elim]
                exact Or.inl (hm12 y h1m h2a)
              · rcases (mem_support_append_iff qA r2_tail y).1 h2b with h2' | h2'
                · rcases hqAi y h2' with h | h
                  · have h1m : y ∈ m1.support := by
                      rcases (mem_support_append_iff m1 _ y).1 hy1 with hm | hm
                      · exact hm
                      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
                        rcases hm with hm | hm <;> [exact hm ▸ Walk.end_mem_support m1; exact (hw_nB1s' (mem_of_eq_mem hm.symm hyB)).elim]
                    exact Or.inl (hm12 y h1m (h.symm ▸ Walk.end_mem_support m2))
                  · exact (Finset.disjoint_left.1 hDKA hyB h).elim
                · simp only [r2_tail, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2'
                  rcases h2' with h | h | hB'
                  · exact (Finset.disjoint_left.1 hDKA hyB (mem_of_eq_mem h hcAK)).elim
                  · exact (hz_nB1s' (mem_of_eq_mem h.symm hyB)).elim
                  · rcases hqBi y hB' with h | h
                    · exact (hw_nB1s' (mem_of_eq_mem h.symm hyB)).elim
                    · exact (Finset.disjoint_left.1 hDKB hyB h).elim⟩
      have hxu1 : x ≠ R.u₁ := fun h => hns (h ▸ hwx.symm)
      have hwK2' : R.w₁ ∉ R.K₂ := fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₁
      have hwK3' : R.w₁ ∉ R.K₃ := fun h => Finset.disjoint_left.1 R.hK₃B₂ h R.hw₁
      by_cases hxB1 : x ∈ R.B₁
      · -- `x ∈ R.B₁`, `x ≠ u₁`: pick `uA ∈ {u₂, u₃} \ {x}`, apply `menger_two_paths_to_set` in `R.B₁` from `u₁` to `{x, uA}`!
        have ⟨uA, huAB, hxuA, hu1uA, hchoose⟩ : ∃ uA ∈ R.B₁, x ≠ uA ∧ R.u₁ ≠ uA ∧ (uA = R.u₂ ∨ uA = R.u₃) := by
          by_cases h : x = R.u₂
          · exact ⟨R.u₃, R.hu₃, h ▸ hu23', hu13', Or.inr rfl⟩
          · exact ⟨R.u₂, R.hu₂, h, hu12', Or.inl rfl⟩
        obtain ⟨t1, ht1, t2, ht2, ht12, m1, m2, hm1p, hm2p, hm1s, hm2s, _, _, hm12⟩ :=
          menger_two_paths_to_set hR1_2 R.hu₁ (show ({x, uA} : Finset V) ⊆ R.B₁ by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption)
            (by simp [hxu1.symm, hu1uA]) (by simp [hxuA])
        have hrun : ∀ (ma : G.Walk R.u₁ x) (mb : G.Walk R.u₁ uA),
            ma.IsPath → (∀ y ∈ ma.support, y ∈ R.B₁) →
            mb.IsPath → (∀ y ∈ mb.support, y ∈ R.B₁) →
            (∀ y ∈ ma.support, y ∈ mb.support → y = R.u₁) →
            ∃ (r1 : G.Walk R.u₁ R.w₁) (r2 : G.Walk R.u₁ R.w₁),
              r1.IsPath ∧ r2.IsPath ∧ z ∈ r2.support ∧
              (∀ y ∈ r1.support, y = R.w₁ ∨ y ∈ B1s') ∧
              (∀ y ∈ r2.support, y ∈ R.B₁ ∨ y ∈ R.K₂ ∨ y ∈ R.K₃ ∨ y = R.w₁ ∨ y = z) ∧
              (∀ y ∈ r1.support, y ∈ r2.support → y = R.u₁ ∨ y = R.w₁) := fun ma mb hmap hmas hmbp hmbs hmab => by
          rcases hchoose with rfl | rfl
          · exact hmk2 ma mb q2u q3wc h23' hcz2 hcz3 R.hK23 hDK₂' hDK₃' R.hzK₂ R.hzK₃ R.hK₂_a R.hK₃_a hwK2' hwK3' R.hu₂
              (Or.inl (Finset.Subset.refl _)) (Or.inr (Finset.Subset.refl _)) hmap (fun y hy => Finset.mem_union_left _ (hmas y hy)) hmbp hmbs hmab hq2up hq2ui hq3wcp hq3wci
          · exact hmk2 ma mb q3u q2wc h23'.symm hcz3 hcz2 R.hK23.symm hDK₃' hDK₂' R.hzK₃ R.hzK₂ R.hK₃_a R.hK₂_a hwK3' hwK2' R.hu₃
              (Or.inr (Finset.Subset.refl _)) (Or.inl (Finset.Subset.refl _)) hmap (fun y hy => Finset.mem_union_left _ (hmas y hy)) hmbp hmbs hmab hq3up hq3ui hq2wcp hq2wci
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
        rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
        · exact (ht12 rfl).elim
        · exact hrun m1 m2 hm1p hm1s hm2p hm2s hm12
        · exact hrun m2 m1 hm2p hm2s hm1p hm1s (fun y hy1 hy2 => hm12 y hy2 hy1)
        · exact (ht12 rfl).elim
      · -- `x ∈ D`: `two_paths_from_D_to_B1` hits `t1 ∈ {u₁, u₂, u₃}`; take first hit `y1 ∈ R.B₁`!
        have hxD : x ∈ Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z}) :=
          (Finset.mem_union.1 hxB1s').resolve_left hxB1
        obtain ⟨t1, ht1, _, _, _, p1, _, hp1p, _, hp1s, _, _, _, _⟩ :=
          two_paths_from_D_to_B1 h3 hu12' hu13' hu23' R.hu₁ R.hu₂ R.hu₃ hBD' hw_nB1s' hxD hbd'
        have ht1B : t1 ∈ R.B₁ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht1
          rcases ht1 with rfl | rfl | rfl <;> [exact R.hu₁; exact R.hu₂; exact R.hu₃]
        obtain ⟨y1, hy1B, p1', hp1'p, hp1'sub, hp1'f⟩ := first_hit_in_set p1 (R.B₁ : Set V) ht1B
        have hp1's : ∀ y ∈ p1'.support, y ∈ B1s' := fun y hy => hp1s y (hp1'sub y hy)
        by_cases hy1u : y1 = R.u₁
        · obtain ⟨rB, hrBp, hrBi⟩ := path_in_B hR1_2 R.hu₁ R.hu₂
          exact hmk2 (p1'.copy rfl hy1u).reverse rB q2u q3wc h23' hcz2 hcz3 R.hK23 hDK₂' hDK₃' R.hzK₂ R.hzK₃ R.hK₂_a R.hK₃_a hwK2' hwK3' R.hu₂
            (Or.inl (Finset.Subset.refl _)) (Or.inr (Finset.Subset.refl _))
            (by rw [Walk.isPath_def, Walk.support_reverse, List.nodup_reverse, Walk.support_copy]; exact hp1'p.support_nodup)
            (fun y hy => by rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hy; exact hp1's y hy)
            hrBp hrBi
            (fun y hy1 hy2 => by
              rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hy1
              exact (hp1'f y hy1 (hrBi y hy2)).trans hy1u)
            hq2up hq2ui hq3wcp hq3wci
        · have ⟨uA, huAB, hy1uA, hu1uA, hchoose⟩ : ∃ uA ∈ R.B₁, y1 ≠ uA ∧ R.u₁ ≠ uA ∧ (uA = R.u₂ ∨ uA = R.u₃) := by
            by_cases h : y1 = R.u₂
            · exact ⟨R.u₃, R.hu₃, h ▸ hu23', hu13', Or.inr rfl⟩
            · exact ⟨R.u₂, R.hu₂, h, hu12', Or.inl rfl⟩
          obtain ⟨s1, hs1, s2, hs2, hs12, m1, m2, hm1p, hm2p, hm1s, hm2s, _, _, hm12⟩ :=
            menger_two_paths_to_set hR1_2 R.hu₁ (show ({y1, uA} : Finset V) ⊆ R.B₁ by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption)
              (by simp [Ne.symm hy1u, hu1uA]) (by simp [hy1uA])
          have hrunD : ∀ (ma : G.Walk R.u₁ y1) (mb : G.Walk R.u₁ uA),
              ma.IsPath → (∀ y ∈ ma.support, y ∈ R.B₁) →
              mb.IsPath → (∀ y ∈ mb.support, y ∈ R.B₁) →
              (∀ y ∈ ma.support, y ∈ mb.support → y = R.u₁) →
              ∃ (r1 : G.Walk R.u₁ R.w₁) (r2 : G.Walk R.u₁ R.w₁),
                r1.IsPath ∧ r2.IsPath ∧ z ∈ r2.support ∧
                (∀ y ∈ r1.support, y = R.w₁ ∨ y ∈ B1s') ∧
                (∀ y ∈ r2.support, y ∈ R.B₁ ∨ y ∈ R.K₂ ∨ y ∈ R.K₃ ∨ y = R.w₁ ∨ y = z) ∧
                (∀ y ∈ r1.support, y ∈ r2.support → y = R.u₁ ∨ y = R.w₁) := fun ma mb hmap hmas hmbp hmbs hmab => by
            let m1x : G.Walk R.u₁ x := ma.append p1'.reverse
            have hm1xp : m1x.IsPath := isPath_append_of_inter hmap hp1'p.reverse fun y hy1 hy2 => by
              rw [Walk.support_reverse, List.mem_reverse] at hy2
              exact hp1'f y hy2 (hmas y hy1)
            have hm1xs : ∀ y ∈ m1x.support, y ∈ B1s' := fun y hy => by
              rcases (mem_support_append_iff ma p1'.reverse y).1 hy with h1 | h2
              · exact Finset.mem_union_left _ (hmas y h1)
              · rw [Walk.support_reverse, List.mem_reverse] at h2; exact hp1's y h2
            have hm1mb : ∀ y ∈ m1x.support, y ∈ mb.support → y = R.u₁ := fun y hy1 hy2 => by
              rcases (mem_support_append_iff ma p1'.reverse y).1 hy1 with h1 | h2
              · exact hmab y h1 hy2
              · rw [Walk.support_reverse, List.mem_reverse] at h2
                have heq := hp1'f y h2 (hmbs y hy2)
                exact hmab y (heq ▸ Walk.end_mem_support ma) hy2
            rcases hchoose with rfl | rfl
            · exact hmk2 m1x mb q2u q3wc h23' hcz2 hcz3 R.hK23 hDK₂' hDK₃' R.hzK₂ R.hzK₃ R.hK₂_a R.hK₃_a hwK2' hwK3' R.hu₂
                (Or.inl (Finset.Subset.refl _)) (Or.inr (Finset.Subset.refl _)) hm1xp hm1xs hmbp hmbs hm1mb hq2up hq2ui hq3wcp hq3wci
            · exact hmk2 m1x mb q3u q2wc h23'.symm hcz3 hcz2 R.hK23.symm hDK₃' hDK₂' R.hzK₃ R.hzK₂ R.hK₃_a R.hK₂_a hwK3' hwK2' R.hu₃
                (Or.inr (Finset.Subset.refl _)) (Or.inl (Finset.Subset.refl _)) hm1xp hm1xs hmbp hmbs hm1mb hq3up hq3ui hq2wcp hq2wci
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · exact (hs12 rfl).elim
          · exact hrunD m1 m2 hm1p hm1s hm2p hm2s hm12
          · exact hrunD m2 m1 hm2p hm2s hm1p hm1s (fun y hy1 hy2 => hm12 y hy2 hy1)
          · exact (hs12 rfl).elim
    obtain ⟨r1, r2, hr1p, hr2p, hz_r2, hr1i, hr2i, hr12⟩ := hdisj_paths
    have hga : IsGoodVertex G c₁ := isGoodVertex_m1_of_two_paths huw hu1z hw1z hboth.1.symm hboth.2.symm hcz1
      r2 r1.reverse hr2p hr1p.reverse
      (by have h1 := two_le_length_of_mem_interior r2 hz_r2 hu1z.symm hw1z.symm
          have h2 : 1 ≤ r1.length := by
            by_contra h0; push Not at h0
            exact huw (Walk.eq_of_length_eq_zero (by omega : r1.length = 0))
          simp only [Walk.length_reverse]; omega)
      (fun y hy1 hy2 => hr12 y (by simpa [Walk.support_reverse] using hy2) hy1)
      (fun hm => by
        rcases hr2i c₁ hm with h | h | h | h | h
        · exact Finset.disjoint_left.1 R.hK₁B₁ R.hK₁_a h
        · exact Finset.disjoint_left.1 R.hK12 R.hK₁_a h
        · exact Finset.disjoint_left.1 R.hK13 R.hK₁_a h
        · exact hwK1 (mem_of_eq_mem h.symm R.hK₁_a)
        · exact R.hzK₁ (mem_of_eq_mem h.symm R.hK₁_a))
      (fun hm => by
        rw [Walk.support_reverse, List.mem_reverse] at hm
        rcases hr1i c₁ hm with h | h
        · exact hwK1 (mem_of_eq_mem h.symm R.hK₁_a)
        · exact Finset.disjoint_left.1 hDK₁' h R.hK₁_a) hz_r2
    exact Finset.card_pos.2 ⟨c₁, Finset.mem_inter.2 ⟨(mem_goodSet G c₁).2 hga, R.hK₁_a⟩⟩
  have hm2 : 2 ≤ R.K₁.card := by
    by_contra hlt2; have hm1 : R.K₁.card = 1 := by have := Finset.card_pos.2 ⟨c₁, R.hK₁_a⟩; omega
    obtain ⟨_, hu, hw⟩ := branch_m1_adj h3 hm1 R.hK₁_a R.hbound₁
    exact hboth ⟨hu, hw⟩
  have hltK : R.K₁.card + 2 < n := by
    have := Finset.card_pos.2 ⟨c₂, R.hK₂_a⟩; have := Finset.card_pos.2 ⟨c₃, R.hK₃_a⟩; omega
  have hbr : (¬ G.Adj R.w₁ c₁ ∧ ∃ (r₁ : G.Walk R.u₁ R.w₁) (r₂ : G.Walk R.w₁ c₁),
      r₁.IsPath ∧ r₂.IsPath ∧
      (∀ y ∈ r₁.support, y ∈ R.K₁ ∪ {R.u₁, R.w₁} → y = R.u₁ ∨ y = R.w₁) ∧
      (∀ y ∈ r₂.support, y ∈ R.K₁ ∪ {R.u₁, R.w₁} → y = R.w₁ ∨ y = c₁) ∧
      (∀ y ∈ r₁.support, y ∈ r₂.support → y = R.w₁)) ∨
    (¬ G.Adj R.u₁ c₁ ∧ ∃ (r₁ : G.Walk R.w₁ R.u₁) (r₂ : G.Walk R.u₁ c₁),
      r₁.IsPath ∧ r₂.IsPath ∧
      (∀ y ∈ r₁.support, y ∈ R.K₁ ∪ {R.u₁, R.w₁} → y = R.w₁ ∨ y = R.u₁) ∧
      (∀ y ∈ r₂.support, y ∈ R.K₁ ∪ {R.u₁, R.w₁} → y = R.u₁ ∨ y = c₁) ∧
      (∀ y ∈ r₁.support, y ∈ r₂.support → y = R.u₁)) := by
    -- Construct `p_uw : u₁ → w₁` inside `B₁ ∪ K₂` (avoiding `K₁, K₃, z`) and `p_wc : w₁ → c₁` inside `K₃ ∪ {z, c₁}`!
    obtain ⟨rB1, hrB1p, hrB1i⟩ := path_in_B hR1_2 R.hu₁ R.hu₂
    obtain ⟨p2c, hp2cp, hp2ci⟩ : ∃ p : G.Walk R.u₂ R.w₁, p.IsPath ∧ ∀ y ∈ p.support, y = R.u₂ ∨ y = R.w₁ ∨ y ∈ R.K₂ :=
      ⟨R.p₂.copy rfl hw12'.symm, by rw [Walk.isPath_def, Walk.support_copy]; exact R.hp₂_path.support_nodup,
       fun y hy => by rw [Walk.support_copy] at hy; rcases R.hp₂_in y hy with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl (h.trans hw12'.symm)); exact Or.inr (Or.inr h)]⟩
    let r1_uw : G.Walk R.u₁ R.w₁ := rB1.append p2c
    have hr1_p : r1_uw.IsPath := isPath_append_of_inter hrB1p hp2cp fun y hy1 hy2 => by
      have hB1 := hrB1i y hy1
      rcases hp2ci y hy2 with h | h | h
      · exact h
      · exact (Finset.disjoint_left.1 R.hB12 hB1 (mem_of_eq_mem h R.hw₁)).elim
      · exact (Finset.disjoint_left.1 R.hK₂B₁ h hB1).elim
    have hr1_i : ∀ y ∈ r1_uw.support, y ∈ R.B₁ ∨ y ∈ R.K₂ ∨ y = R.w₁ := fun y hy => by
      rcases (mem_support_append_iff rB1 p2c y).1 hy with h1 | h2
      · exact Or.inl (hrB1i y h1)
      · rcases hp2ci y h2 with rfl | rfl | hK2 <;> [exact Or.inl R.hu₂; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl hK2)]
    obtain ⟨q3w, hq3wp, hq3wi⟩ := dropUntil_a_rev_in (fun h => Finset.disjoint_left.1 R.hK₃B₁ h R.hu₃) R.hK₃_a R.hp₃_path R.ha₃_p₃ R.hp₃_in
    let q3wc : G.Walk R.w₁ c₃ := q3w.copy (hw12'.trans hw23').symm rfl
    have hq3wcp : q3wc.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq3wp.support_nodup
    have hq3wci : ∀ y ∈ q3wc.support, y = R.w₁ ∨ y ∈ R.K₃ := fun y hy => by
      rw [Walk.support_copy] at hy; rcases hq3wi y hy with h | h <;> [exact Or.inl ((hw12'.trans hw23') ▸ h); exact Or.inr h]
    by_cases hwa : G.Adj R.w₁ c₁
    · -- `¬ G.Adj R.u₁ c₁`: `r₁ = p3c.rev` (`w₁ → u₁` via `K₃ ∪ B₁`), `r₂ = r_ua` (`u₁ → c₁` via `B₁ ∪ K₂ ∪ {z}`)!
      obtain ⟨rB3, hrB3p, hrB3i⟩ := path_in_B hR1_2 R.hu₁ R.hu₃
      let p3c : G.Walk R.u₃ R.w₁ := R.p₃.copy rfl (hw12'.trans hw23').symm
      have hp3cp : p3c.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact R.hp₃_path.support_nodup
      have hp3ci : ∀ y ∈ p3c.support, y = R.u₃ ∨ y = R.w₁ ∨ y ∈ R.K₃ := fun y hy => by
        rw [Walk.support_copy] at hy; rcases R.hp₃_in y hy with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl ((hw12'.trans hw23') ▸ h)); exact Or.inr (Or.inr h)]
      let r1_wu : G.Walk R.w₁ R.u₁ := (rB3.append p3c).reverse
      have hr1_wup : r1_wu.IsPath := (isPath_append_of_inter hrB3p hp3cp fun y hy1 hy2 => by
        have hB1 := hrB3i y hy1
        rcases hp3ci y hy2 with h | h | h
        · exact h
        · exact (Finset.disjoint_left.1 R.hB12 hB1 (mem_of_eq_mem h R.hw₁)).elim
        · exact (Finset.disjoint_left.1 R.hK₃B₁ h hB1).elim).reverse
      -- Use `r₁ = p3_wu`? Wait: `r_ua` uses `rB1(u₁ → u₂)` which could intersect `rB3(u₁ → u₃)` in `B₁`!
      -- Fix: use `menger_two_paths_to_set` in `B₁` from `u₁` to `{u₂, u₃}`!!
      obtain ⟨t1, ht1, t2, ht2, ht12, m1, m2, hm1p, hm2p, hm1s, hm2s, _, _, hm12⟩ :=
        menger_two_paths_to_set hR1_2 R.hu₁ (show ({R.u₂, R.u₃} : Finset V) ⊆ R.B₁ by intro y hy; simp at hy; rcases hy with rfl | rfl <;> [exact R.hu₂; exact R.hu₃])
          (by simp [hu12', hu13']) (by simp [hu23'])
      have hmk : ∀ {cA cB uA uB : V} {KA KB : Finset V}
          (pA : G.Walk uA R.w₁) (qB : G.Walk uB cB) (ma : G.Walk R.u₁ uA) (mb : G.Walk R.u₁ uB),
          uA ≠ uB → cB ≠ c₁ → G.Adj cB z → Disjoint KA KB → Disjoint R.K₁ KA → Disjoint R.K₁ KB →
          Disjoint KA R.B₁ → Disjoint KB R.B₁ → Disjoint KA R.B₂ → Disjoint KB R.B₂ →
          z ∉ KA → z ∉ KB → cB ∈ KB → uA ∈ R.B₁ → uB ∈ R.B₁ →
          pA.IsPath → (∀ y ∈ pA.support, y = uA ∨ y = R.w₁ ∨ y ∈ KA) →
          qB.IsPath → (∀ y ∈ qB.support, y = uB ∨ y ∈ KB) →
          ma.IsPath → (∀ y ∈ ma.support, y ∈ R.B₁) →
          mb.IsPath → (∀ y ∈ mb.support, y ∈ R.B₁) →
          (∀ y ∈ ma.support, y ∈ mb.support → y = R.u₁) →
          ∃ (r₁ : G.Walk R.w₁ R.u₁) (r₂ : G.Walk R.u₁ c₁),
            r₁.IsPath ∧ r₂.IsPath ∧
            (∀ y ∈ r₁.support, y ∈ R.K₁ ∪ {R.u₁, R.w₁} → y = R.w₁ ∨ y = R.u₁) ∧
            (∀ y ∈ r₂.support, y ∈ R.K₁ ∪ {R.u₁, R.w₁} → y = R.u₁ ∨ y = c₁) ∧
            (∀ y ∈ r₁.support, y ∈ r₂.support → y = R.u₁) := by
        intro cA cB uA uB KA KB pA qB ma mb _ hBc1 hBcz hKAB hK1A hK1B hKAB1 hKBB1 hKAB2 hKBB2 hzKA hzKB hcBK huAB huBB
          hpAp hpAi hqBp hqBi hmap hmai hmbp hmbi hmab
        let r₁ : G.Walk R.w₁ R.u₁ := (ma.append pA).reverse
        let r₂ : G.Walk R.u₁ c₁ := mb.append (qB.append (.cons hBcz (.cons hcz1.symm .nil)))
        have hr1p : r₁.IsPath := (isPath_append_of_inter hmap hpAp fun y hy1 hy2 => by
          have hB1 := hmai y hy1
          rcases hpAi y hy2 with h | h | h
          · exact h
          · exact (Finset.disjoint_left.1 R.hB12 hB1 (mem_of_eq_mem h R.hw₁)).elim
          · exact (Finset.disjoint_left.1 hKAB1 h hB1).elim).reverse
        have hqBz : (qB.append (.cons hBcz (.cons hcz1.symm .nil))).IsPath :=
          isPath_append_of_inter hqBp (by rw [Walk.isPath_def]; simp [G.ne_of_adj hBcz, G.ne_of_adj hcz1.symm, hBc1])
            fun y hy1 hy2 => by
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy2
              rcases hqBi y hy1 with h | hKB <;> rcases hy2 with hyc | hyz | hyc1
              · exact (Finset.disjoint_left.1 hKBB1 (mem_of_eq_mem (h.symm.trans hyc) hcBK) huBB).elim
              · exact (R.hzB₁ (mem_of_eq_mem (hyz.symm.trans h) huBB)).elim
              · exact (Finset.disjoint_left.1 R.hK₁B₁ (mem_of_eq_mem (h.symm.trans hyc1) R.hK₁_a) huBB).elim
              · exact hyc
              · exact (hzKB (mem_of_eq_mem hyz.symm hKB)).elim
              · exact (Finset.disjoint_left.1 hK1B (mem_of_eq_mem hyc1 R.hK₁_a) hKB).elim
        have hr2p : r₂.IsPath := isPath_append_of_inter hmbp hqBz fun y hy1 hy2 => by
          have hB1 := hmbi y hy1
          rcases (mem_support_append_iff qB _ y).1 hy2 with h1 | h2
          · rcases hqBi y h1 with h | h <;> [exact h; exact (Finset.disjoint_left.1 hKBB1 h hB1).elim]
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with h | h | h
            · exact (Finset.disjoint_left.1 hKBB1 (mem_of_eq_mem h hcBK) hB1).elim
            · exact (R.hzB₁ (mem_of_eq_mem h.symm hB1)).elim
            · exact (Finset.disjoint_left.1 R.hK₁B₁ (mem_of_eq_mem h R.hK₁_a) hB1).elim
        refine ⟨r₁, r₂, hr1p, hr2p, fun y hy hyF => ?_, fun y hy hyF => ?_, fun y hy1 hy2 => ?_⟩
        · rw [Walk.support_reverse, List.mem_reverse] at hy
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyF
          rcases (mem_support_append_iff ma pA y).1 hy with h1 | h2
          · have hB1 := hmai y h1
            rcases hxF : hyF with hK | hu | hw
            · exact (Finset.disjoint_left.1 R.hK₁B₁ hK hB1).elim
            · exact Or.inr hu
            · exact (Finset.disjoint_left.1 R.hB12 hB1 (mem_of_eq_mem hw R.hw₁)).elim
          · rcases hpAi y h2 with h | h | hKA
            · rcases hyF with hK | hu | hw
              · exact (Finset.disjoint_left.1 R.hK₁B₁ hK (mem_of_eq_mem h huAB)).elim
              · exact Or.inr hu
              · exact (Finset.disjoint_left.1 R.hB12 (mem_of_eq_mem h huAB) (mem_of_eq_mem hw R.hw₁)).elim
            · exact Or.inl h
            · rcases hyF with hK | hu | hw
              · exact (Finset.disjoint_left.1 hK1A hK hKA).elim
              · exact (Finset.disjoint_left.1 hKAB1 hKA (mem_of_eq_mem hu R.hu₁)).elim
              · exact (Finset.disjoint_left.1 hKAB2 hKA (mem_of_eq_mem hw R.hw₁)).elim
        · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyF
          rcases (mem_support_append_iff mb _ y).1 hy with h1 | h2
          · have hB1 := hmbi y h1
            rcases hyF with hK | hu | hw
            · exact (Finset.disjoint_left.1 R.hK₁B₁ hK hB1).elim
            · exact Or.inl hu
            · exact (Finset.disjoint_left.1 R.hB12 hB1 (mem_of_eq_mem hw R.hw₁)).elim
          · rcases (mem_support_append_iff qB _ y).1 h2 with h2' | h2'
            · rcases hqBi y h2' with h | hKB
              · rcases hyF with hK | hu | hw
                · exact (Finset.disjoint_left.1 R.hK₁B₁ hK (mem_of_eq_mem h huBB)).elim
                · exact Or.inl hu
                · exact (Finset.disjoint_left.1 R.hB12 (mem_of_eq_mem h huBB) (mem_of_eq_mem hw R.hw₁)).elim
              · rcases hyF with hK | hu | hw
                · exact (Finset.disjoint_left.1 hK1B hK hKB).elim
                · exact (Finset.disjoint_left.1 hKBB1 hKB (mem_of_eq_mem hu R.hu₁)).elim
                · exact (Finset.disjoint_left.1 hKBB2 hKB (mem_of_eq_mem hw R.hw₁)).elim
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2'
              rcases h2' with h | h | h
              · rcases hyF with hK | hu | hw
                · exact (Finset.disjoint_left.1 hK1B hK (mem_of_eq_mem h hcBK)).elim
                · exact (Finset.disjoint_left.1 hKBB1 (mem_of_eq_mem h hcBK) (mem_of_eq_mem hu R.hu₁)).elim
                · exact (Finset.disjoint_left.1 hKBB2 (mem_of_eq_mem h hcBK) (mem_of_eq_mem hw R.hw₁)).elim
              · rcases hyF with hK | hu | hw
                · exact (R.hzK₁ (mem_of_eq_mem h.symm hK)).elim
                · exact (hu1z (hu.symm.trans h)).elim
                · exact (hw1z (hw.symm.trans h)).elim
              · exact Or.inr h
        · rw [Walk.support_reverse, List.mem_reverse] at hy1
          rcases (mem_support_append_iff ma pA y).1 hy1 with h1a | h1b <;>
          rcases (mem_support_append_iff mb _ y).1 hy2 with h2a | h2b
          · exact hmab y h1a h2a
          · have hB1 := hmai y h1a
            rcases (mem_support_append_iff qB _ y).1 h2b with h2' | h2'
            · rcases hqBi y h2' with h | h
              · exact hmab y h1a (h.symm ▸ Walk.end_mem_support mb)
              · exact (Finset.disjoint_left.1 hKBB1 h hB1).elim
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2'
              rcases h2' with h | h | h
              · exact (Finset.disjoint_left.1 hKBB1 (mem_of_eq_mem h hcBK) hB1).elim
              · exact (R.hzB₁ (mem_of_eq_mem h.symm hB1)).elim
              · exact (Finset.disjoint_left.1 R.hK₁B₁ (mem_of_eq_mem h R.hK₁_a) hB1).elim
          · have hB1 := hmbi y h2a
            rcases hpAi y h1b with h | h | h
            · exact hmab y (h.symm ▸ Walk.end_mem_support ma) h2a
            · exact (Finset.disjoint_left.1 R.hB12 hB1 (mem_of_eq_mem h R.hw₁)).elim
            · exact (Finset.disjoint_left.1 hKAB1 h hB1).elim
          · rcases hpAi y h1b with h | h | hKA <;> rcases (mem_support_append_iff qB _ y).1 h2b with h2' | h2'
            · rcases hqBi y h2' with h' | h'
              · exact hmab y (h.symm ▸ Walk.end_mem_support ma) (h'.symm ▸ Walk.end_mem_support mb)
              · exact (Finset.disjoint_left.1 hKBB1 h' (mem_of_eq_mem h huAB)).elim
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2'
              rcases h2' with h' | h' | h'
              · exact (Finset.disjoint_left.1 hKBB1 (mem_of_eq_mem h' hcBK) (mem_of_eq_mem h huAB)).elim
              · exact (R.hzB₁ (mem_of_eq_mem (h'.symm.trans h) huAB)).elim
              · exact (Finset.disjoint_left.1 R.hK₁B₁ (mem_of_eq_mem h' R.hK₁_a) (mem_of_eq_mem h huAB)).elim
            · rcases hqBi y h2' with h' | h'
              · exact (Finset.disjoint_left.1 R.hB12 (mem_of_eq_mem h' huBB) (mem_of_eq_mem h R.hw₁)).elim
              · exact (Finset.disjoint_left.1 hKBB2 h' (mem_of_eq_mem h R.hw₁)).elim
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2'
              rcases h2' with h' | h' | h'
              · exact (Finset.disjoint_left.1 hKBB2 (mem_of_eq_mem h' hcBK) (mem_of_eq_mem h R.hw₁)).elim
              · exact (hw1z (h.symm.trans h')).elim
              · exact (Finset.disjoint_left.1 R.hK₁B₂ (mem_of_eq_mem h' R.hK₁_a) (mem_of_eq_mem h R.hw₁)).elim
            · rcases hqBi y h2' with h' | h'
              · exact (Finset.disjoint_left.1 hKAB1 hKA (mem_of_eq_mem h' huBB)).elim
              · exact (Finset.disjoint_left.1 hKAB hKA h').elim
            · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2'
              rcases h2' with h' | h' | h'
              · exact (Finset.disjoint_left.1 hKAB hKA (mem_of_eq_mem h' hcBK)).elim
              · exact (hzKA (mem_of_eq_mem h'.symm hKA)).elim
              · exact (Finset.disjoint_left.1 hK1A (mem_of_eq_mem h' R.hK₁_a) hKA).elim
      obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₂) R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
      obtain ⟨q3u, hq3up, hq3ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₃B₂ h R.hw₃) R.hK₃_a R.hp₃_path R.ha₃_p₃ R.hp₃_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
      rcases ht1 with rfl | rfl <;> rcases ht2 with rfl | rfl
      · exact (ht12 rfl).elim
      · exact Or.inr ⟨fun hua => hboth ⟨hua, hwa⟩, hmk (cA := c₂) (cB := c₃) p2c q3u m1 m2 hu23' h13'.symm hcz3
          R.hK23 R.hK12 R.hK13 R.hK₂B₁ R.hK₃B₁ R.hK₂B₂ R.hK₃B₂ R.hzK₂ R.hzK₃ R.hK₃_a R.hu₂ R.hu₃
          hp2cp hp2ci hq3up hq3ui hm1p hm1s hm2p hm2s hm12⟩
      · exact Or.inr ⟨fun hua => hboth ⟨hua, hwa⟩, hmk (cA := c₃) (cB := c₂) p3c q2u m1 m2 hu23'.symm h12'.symm hcz2
          R.hK23.symm R.hK13 R.hK12 R.hK₃B₁ R.hK₂B₁ R.hK₃B₂ R.hK₂B₂ R.hzK₃ R.hzK₂ R.hK₂_a R.hu₃ R.hu₂
          hp3cp hp3ci hq2up hq2ui hm1p hm1s hm2p hm2s hm12⟩
      · exact (ht12 rfl).elim
    · -- `¬ G.Adj R.w₁ c₁`: `r₁ = r1_uw` (`u₁ → w₁` via `B₁ ∪ K₂`), `r₂ = q3wc ++ [z, c₁]` (`w₁ → c₁` via `K₃ ∪ {z}`)!
      let r2_wc : G.Walk R.w₁ c₁ := q3wc.append (.cons hcz3 (.cons hcz1.symm .nil))
      have hr2p : r2_wc.IsPath := isPath_append_of_inter hq3wcp
        (by rw [Walk.isPath_def]; simp [G.ne_of_adj hcz3, G.ne_of_adj hcz1.symm, h13'.symm])
        fun y hy1 hy2 => by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hy2
          rcases hq3wci y hy1 with h | hK3 <;> rcases hy2 with hyc | hyz | hyc1
          · exact (Finset.disjoint_left.1 R.hK₃B₂ (mem_of_eq_mem hyc R.hK₃_a) (mem_of_eq_mem h R.hw₁)).elim
          · exact (hw1z (h.symm.trans hyz)).elim
          · exact (Finset.disjoint_left.1 R.hK₁B₂ (mem_of_eq_mem hyc1 R.hK₁_a) (mem_of_eq_mem h R.hw₁)).elim
          · exact hyc
          · exact (R.hzK₃ (mem_of_eq_mem hyz.symm hK3)).elim
          · exact (Finset.disjoint_left.1 R.hK13 (mem_of_eq_mem hyc1 R.hK₁_a) hK3).elim
      exact Or.inl ⟨hwa, r1_uw, r2_wc, hr1_p, hr2p,
        fun y hy hyF => by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyF
          rcases hr1_i y hy with h | h | h
          · rcases hyF with hK | hu | hw <;> [exact (Finset.disjoint_left.1 R.hK₁B₁ hK h).elim; exact Or.inl hu; exact (Finset.disjoint_left.1 R.hB12 h (mem_of_eq_mem hw R.hw₁)).elim]
          · rcases hyF with hK | hu | hw <;> [exact (Finset.disjoint_left.1 R.hK12 hK h).elim; exact (Finset.disjoint_left.1 R.hK₂B₁ h (mem_of_eq_mem hu R.hu₁)).elim; exact (Finset.disjoint_left.1 R.hK₂B₂ h (mem_of_eq_mem hw R.hw₁)).elim]
          · exact Or.inr h,
        fun y hy hyF => by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hyF
          rcases (mem_support_append_iff q3wc _ y).1 hy with h1 | h2
          · rcases hq3wci y h1 with h | hK3
            · exact Or.inl h
            · rcases hyF with hK | hu | hw <;> [exact (Finset.disjoint_left.1 R.hK13 hK hK3).elim; exact (Finset.disjoint_left.1 R.hK₃B₁ hK3 (mem_of_eq_mem hu R.hu₁)).elim; exact (Finset.disjoint_left.1 R.hK₃B₂ hK3 (mem_of_eq_mem hw R.hw₁)).elim]
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with h | h | h
            · rcases hyF with hK | hu | hw <;> [exact (Finset.disjoint_left.1 R.hK13 hK (mem_of_eq_mem h R.hK₃_a)).elim; exact (Finset.disjoint_left.1 R.hK₃B₁ (mem_of_eq_mem h R.hK₃_a) (mem_of_eq_mem hu R.hu₁)).elim; exact (Finset.disjoint_left.1 R.hK₃B₂ (mem_of_eq_mem h R.hK₃_a) (mem_of_eq_mem hw R.hw₁)).elim]
            · rcases hyF with hK | hu | hw <;> [exact (R.hzK₁ (mem_of_eq_mem h.symm hK)).elim; exact (hu1z (hu.symm.trans h)).elim; exact (hw1z (hw.symm.trans h)).elim]
            · exact Or.inr h,
        fun y hy1 hy2 => by
          rcases (mem_support_append_iff q3wc _ y).1 hy2 with h2a | h2b
          · rcases hr1_i y hy1 with hB1 | hK2 | hw <;> rcases hq3wci y h2a with hw2 | hK3
            · exact (Finset.disjoint_left.1 R.hB12 hB1 (mem_of_eq_mem hw2 R.hw₁)).elim
            · exact (Finset.disjoint_left.1 R.hK₃B₁ hK3 hB1).elim
            · exact (Finset.disjoint_left.1 R.hK₂B₂ hK2 (mem_of_eq_mem hw2 R.hw₁)).elim
            · exact (Finset.disjoint_left.1 R.hK23 hK2 hK3).elim
            · exact hw
            · exact (Finset.disjoint_left.1 R.hK₃B₂ hK3 (mem_of_eq_mem hw R.hw₁)).elim
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2b
            rcases hr1_i y hy1 with hB1 | hK2 | hw <;> rcases h2b with h | h | h
            · exact (Finset.disjoint_left.1 R.hK₃B₁ (mem_of_eq_mem h R.hK₃_a) hB1).elim
            · exact (R.hzB₁ (mem_of_eq_mem h.symm hB1)).elim
            · exact (Finset.disjoint_left.1 R.hK₁B₁ (mem_of_eq_mem h R.hK₁_a) hB1).elim
            · exact (Finset.disjoint_left.1 R.hK23 hK2 (mem_of_eq_mem h R.hK₃_a)).elim
            · exact (R.hzK₂ (mem_of_eq_mem h.symm hK2)).elim
            · exact (Finset.disjoint_left.1 R.hK12 (mem_of_eq_mem h R.hK₁_a) hK2).elim
            · exact (Finset.disjoint_left.1 R.hK₃B₂ (mem_of_eq_mem h R.hK₃_a) (mem_of_eq_mem hw R.hw₁)).elim
            · exact (hw1z (hw.symm.trans h)).elim
            · exact (Finset.disjoint_left.1 R.hK₁B₂ (mem_of_eq_mem h R.hK₁_a) (mem_of_eq_mem hw R.hw₁)).elim⟩
  obtain ⟨v, hvK, hgv⟩ := exists_good_in_K_of_d1_nonadj ih.1 huw huK1 hwK1 R.hK₁_a hm2 hltK hns heF hbr
  exact Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨(mem_goodSet G v).2 hgv, Finset.mem_of_mem_erase hvK⟩⟩

set_option maxHeartbeats 1600000 in
lemma t2_B1s_d2_s0 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n)
    {z a₁ a₂ a₃ : V} (hz_n : G.neighborFinset z = {a₁, a₂, a₃})
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (W : WMDecompG G z a₁ a₂ a₃) (h31 : 3 ≤ W.B₁.card) (hB2 : W.B₂.card = 1) :
    let D : Finset V := Finset.univ \ (W.B₁ ∪ {W.w₁} ∪ W.K₁ ∪ W.K₂ ∪ W.K₃ ∪ {z})
    let B1s : Finset V := W.B₁ ∪ D
    let S0 : Finset V := B1s ∪ {W.w₁}
    let d₀ : ℤ := 2 * (B1s.card : ℤ) - 1 - (edgesIn G S0).card
    let s : ℕ := (if G.Adj W.u₁ W.w₁ then 1 else 0) + (if G.Adj W.u₂ W.w₁ then 1 else 0) + (if G.Adj W.u₃ W.w₁ then 1 else 0)
    let Wnb : Finset V := G.neighborFinset W.w₁ ∩ (B1s \ {W.u₁, W.u₂, W.u₃})
    d₀ = 2 → s = 0 → Wnb = ∅ →
    ∀ u ∈ ({W.u₁, W.u₂, W.u₃} : Finset V), 1 ≤ (goodSet G ∩ B1s.erase u).card := by
  intro D B1s S0 d₀ s Wnb
  obtain ⟨_, hw12, hw23, hu12, hu13, hu23, _, hw_nB1s, _, _, _, _, _, hcv, _⟩ :=
    branch_edge_count_type2 W hz_n h12 h13 h23 h31 hB2
  let s₁ : ℕ := if G.Adj W.u₁ W.w₁ then 1 else 0
  let s₂ : ℕ := if G.Adj W.u₂ W.w₁ then 1 else 0
  let s₃ : ℕ := if G.Adj W.u₃ W.w₁ then 1 else 0
  have he_B1s_eq : (edgesIn G B1s).card + s + Wnb.card = (edgesIn G S0).card := by
    have hsplit : edgesIn G S0 = edgesIn G B1s ∪ (G.neighborFinset W.w₁ ∩ B1s).image (fun x => s(x, W.w₁)) := by
      ext e; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro he0; rw [mem_edgesIn] at he0
        induction e using Sym2.ind with | _ x y =>
        have hx := he0.2 x (by simp); have hy := he0.2 y (by simp)
        simp only [S0, Finset.mem_union, Finset.mem_singleton] at hx hy
        rcases hx with hxB | rfl <;> rcases hy with hyB | rfl
        · exact Or.inl ((mem_edgesIn G B1s _).2 ⟨he0.1, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> assumption⟩)
        · exact Or.inr ⟨x, ⟨he0.1.symm, hxB⟩, rfl⟩
        · exact Or.inr ⟨y, ⟨he0.1, hyB⟩, Sym2.eq_swap⟩
        · exact (G.loopless.irrefl _ he0.1).elim
      · rintro (h | ⟨x, ⟨hwx, hxB⟩, rfl⟩)
        · rw [mem_edgesIn] at h ⊢; exact ⟨h.1, fun t ht => Finset.mem_union_left _ (h.2 t ht)⟩
        · exact (mem_edgesIn G S0 _).2 ⟨hwx.symm, fun t ht => by
            rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl
            · exact Finset.mem_union_left _ hxB
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    have hdisj : Disjoint (edgesIn G B1s) ((G.neighborFinset W.w₁ ∩ B1s).image (fun x => s(x, W.w₁))) :=
      Finset.disjoint_left.2 fun e he1 he2 => by
        rcases Finset.mem_image.1 he2 with ⟨x, _, rfl⟩
        exact hw_nB1s ((mem_edgesIn G B1s _).1 he1 |>.2 W.w₁ (by simp))
    have hinj : Set.InjOn (fun x : V => s(x, W.w₁)) (G.neighborFinset W.w₁ ∩ B1s) := fun x _ y _ hxy => by
      rw [Sym2.eq_iff] at hxy; rcases hxy with ⟨h, _⟩ | ⟨h1, h2⟩ <;> [exact h; exact h1.trans h2]
    have hnb_split : (G.neighborFinset W.w₁ ∩ B1s).card = s + Wnb.card := by
      have hu : G.neighborFinset W.w₁ ∩ B1s = (G.neighborFinset W.w₁ ∩ {W.u₁, W.u₂, W.u₃}) ∪ Wnb := by
        ext x; simp only [Wnb, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx1, hx2⟩; by_cases h : x = W.u₁ ∨ x = W.u₂ ∨ x = W.u₃
          · exact Or.inl ⟨hx1, h⟩
          · exact Or.inr ⟨hx1, hx2, h⟩
        · rintro (⟨hx1, rfl | rfl | rfl⟩ | ⟨hx1, hx2, _⟩)
          · exact ⟨hx1, Finset.mem_union_left _ W.hu₁⟩
          · exact ⟨hx1, Finset.mem_union_left _ W.hu₂⟩
          · exact ⟨hx1, Finset.mem_union_left _ W.hu₃⟩
          · exact ⟨hx1, hx2⟩
      have hd : Disjoint (G.neighborFinset W.w₁ ∩ {W.u₁, W.u₂, W.u₃}) Wnb :=
        Finset.disjoint_left.2 fun x hx1 hx2 => (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).2).2 (Finset.mem_inter.1 hx1).2
      have hs_eq : (G.neighborFinset W.w₁ ∩ {W.u₁, W.u₂, W.u₃}).card = s := by
        have h1 : G.neighborFinset W.w₁ ∩ {W.u₁, W.u₂, W.u₃} =
            (if G.Adj W.u₁ W.w₁ then {W.u₁} else ∅) ∪ (if G.Adj W.u₂ W.w₁ then {W.u₂} else ∅) ∪ (if G.Adj W.u₃ W.w₁ then {W.u₃} else ∅) := by
          ext x
          have hadj_iff : ∀ u : V, (G.Adj W.w₁ u ∧ x = u) ↔ (G.Adj u W.w₁ ∧ x = u) :=
            fun u => ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_union]
          constructor
          · rintro ⟨hx, rfl | rfl | rfl⟩
            · exact Or.inl (Or.inl (by simp [hx.symm]))
            · exact Or.inl (Or.inr (by simp [hx.symm]))
            · exact Or.inr (by simp [hx.symm])
          · rintro ((h | h) | h)
            · split_ifs at h with h1a <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at h
              exact ⟨h ▸ h1a.symm, Or.inl h⟩
            · split_ifs at h with h2a <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at h
              exact ⟨h ▸ h2a.symm, Or.inr (Or.inl h)⟩
            · split_ifs at h with h3a <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at h
              exact ⟨h ▸ h3a.symm, Or.inr (Or.inr h)⟩
        have hcard_u : ∀ (u : V), (if G.Adj u W.w₁ then ({u} : Finset V) else ∅).card = if G.Adj u W.w₁ then 1 else 0 :=
          fun u => by split_ifs <;> simp
        rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hcard_u, hcard_u, hcard_u]
        · exact Finset.disjoint_left.2 fun x hx1 hx2 => by split_ifs at hx1 hx2 <;> simp_all
        · exact Finset.disjoint_left.2 fun x hx1 hx2 => by
            simp only [Finset.mem_union] at hx1; rcases hx1 with hx1 | hx1 <;> split_ifs at hx1 hx2 <;> simp_all
      rw [hu, Finset.card_union_of_disjoint hd, hs_eq]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn (by simp), hnb_split]; omega

  intro hd02 hs0 hWnb0 u _
  have he_B1s : (edgesIn G B1s).card = 2 * B1s.card - 3 := by
    have : Wnb.card = 0 := by simp [hWnb0]
    dsimp only [d₀] at hd02; omega
  -- Check `¬ G.Adj uᵢ uⱼ` first; if `K₃`, ALL 3 of `u₁, u₂, u₃` are good!
  have hnonadj_B1s : ∀ {c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃),
      G.neighborFinset z = {c₁, c₂, c₃} → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      3 ≤ R.B₁.card → R.B₂.card = 1 →
      (edgesIn G (R.B₁ ∪ (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z})))).card =
        2 * (R.B₁ ∪ (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z}))).card - 3 →
      ¬ G.Adj R.u₁ R.u₂ →
      2 ≤ (goodSet G ∩ ((R.B₁ ∪ (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z}))) \ {R.u₁, R.u₂})).card := by
    intro c₁ c₂ c₃ R hzn h12' h13' h23' h31' hB2' heR hnadj
    obtain ⟨_, _, _, hu12', hu13', hu23', _, _, hz_nB1s', hDK₁', hDK₂', hDK₃', _, hcvR, _⟩ :=
      branch_edge_count_type2 R hzn h12' h13' h23' h31' hB2'
    let B1s' := R.B₁ ∪ (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z}))
    have hcvR' : B1s'.card + R.K₁.card + R.K₂.card + R.K₃.card + 2 = Fintype.card V := hcvR
    have h4R : 4 ≤ B1s'.card := by
      by_contra hlt4
      have hc : B1s'.card = 3 := by
        have hle : R.B₁.card ≤ B1s'.card := Finset.card_le_card Finset.subset_union_left
        omega
      have heq3 : B1s' = {R.u₁, R.u₂, R.u₃} := Finset.eq_of_subset_of_card_le
        (fun y hy => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact Finset.mem_union_left _ R.hu₁
          · exact Finset.mem_union_left _ R.hu₂
          · exact Finset.mem_union_left _ R.hu₃)
        (by rw [Finset.card_insert_of_notMem (by simp [hu12', hu13']), Finset.card_pair hu23']; omega) |>.symm
      have hsubE : edgesIn G B1s' ⊆ {s(R.u₁, R.u₃), s(R.u₂, R.u₃)} := fun e he => by
        rw [mem_edgesIn] at he
        induction e using Sym2.ind with | _ x y =>
        have hx := he.2 x (by simp); have hy := he.2 y (by simp)
        simp only [heq3, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
          | exact (G.loopless.irrefl _ he.1).elim
          | exact (hnadj he.1).elim | exact (hnadj he.1.symm).elim | simp [Sym2.eq_swap]
      have hle := (Finset.card_le_card hsubE).trans Finset.card_le_two
      change (edgesIn G B1s').card = 2 * B1s'.card - 3 at heR; omega
    have hcz1 : G.Adj c₁ z := ((SimpleGraph.mem_neighborFinset G z c₁).1 (hzn.symm ▸ by simp)).symm
    have hcz2 : G.Adj c₂ z := ((SimpleGraph.mem_neighborFinset G z c₂).1 (hzn.symm ▸ by simp)).symm
    obtain ⟨q1u, hq1up, hq1ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₁B₂ h R.hw₁) R.hK₁_a R.hp₁_path R.ha₁_p₁ R.hp₁_in
    obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₂) R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
    let mid : G.Walk c₁ R.u₂ := .cons hcz1 (.cons hcz2.symm q2u.reverse)
    have hmid_p : mid.IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, by rw [Walk.support_reverse]; exact List.nodup_reverse.2 hq2up.support_nodup⟩
      · simp only [List.mem_cons, Walk.support_reverse, List.mem_reverse, not_or]
        exact ⟨G.ne_of_adj hcz1, fun hm => by
          rcases hq2ui c₁ hm with h | h <;> [exact Finset.disjoint_left.1 R.hK₁B₁ R.hK₁_a (mem_of_eq_mem h R.hu₂); exact Finset.disjoint_left.1 R.hK12 R.hK₁_a h]⟩
      · rw [Walk.support_reverse, List.mem_reverse]; intro hm
        rcases hq2ui z hm with h | h <;> [exact R.hzB₁ (mem_of_eq_mem h R.hu₂); exact R.hzK₂ h]
    let r : G.Walk R.u₁ R.u₂ := q1u.append mid
    have hrp : r.IsPath := isPath_append_of_inter hq1up hmid_p fun x hx1 hx2 => by
      simp only [mid, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx2
      rcases hq1ui x hx1 with hxu1 | hK1 <;> rcases hx2 with hxd1 | hxz | h2'
      · exact (Finset.disjoint_left.1 R.hK₁B₁ (mem_of_eq_mem (hxu1.symm.trans hxd1) R.hK₁_a) R.hu₁).elim
      · exact (R.hzB₁ (mem_of_eq_mem (hxz.symm.trans hxu1) R.hu₁)).elim
      · rcases hq2ui x h2' with hxu2 | hK2
        · exact (hu12' (hxu1.symm.trans hxu2)).elim
        · exact (Finset.disjoint_left.1 R.hK₂B₁ hK2 (mem_of_eq_mem hxu1 R.hu₁)).elim
      · exact hxd1
      · exact (R.hzK₁ (mem_of_eq_mem hxz.symm hK1)).elim
      · rcases hq2ui x h2' with hxu2 | hK2
        · exact (Finset.disjoint_left.1 R.hK₁B₁ hK1 (mem_of_eq_mem hxu2 R.hu₂)).elim
        · exact (Finset.disjoint_left.1 R.hK12 hK1 hK2).elim
    have hltR : B1s'.card < n := by
      have := Finset.card_pos.2 ⟨c₁, R.hK₁_a⟩; have := Finset.card_pos.2 ⟨c₂, R.hK₂_a⟩; have := Finset.card_pos.2 ⟨c₃, R.hK₃_a⟩; omega
    exact two_good_in_set_nonadj ih hltR h4R (Finset.mem_union_left _ R.hu₁) (Finset.mem_union_left _ R.hu₂) hu12' hnadj heR r hrp
      fun x hx hxB => by
        rcases (mem_support_append_iff q1u mid x).1 hx with h1 | h2
        · rcases hq1ui x h1 with h | h <;> [exact Or.inl h; exact (Finset.disjoint_left.1 hDK₁' hxB h).elim]
        · simp only [mid, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2
          rcases h2 with h | h | h2'
          · exact (Finset.disjoint_left.1 hDK₁' hxB (mem_of_eq_mem h R.hK₁_a)).elim
          · exact (hz_nB1s' (mem_of_eq_mem h.symm hxB)).elim
          · rcases hq2ui x h2' with h | h <;> [exact Or.inr h; exact (Finset.disjoint_left.1 hDK₂' hxB h).elim]
  have hdrop1 : ∀ {T : Finset V}, 2 ≤ (goodSet G ∩ T).card → T ⊆ B1s → 1 ≤ (goodSet G ∩ B1s.erase u).card :=
    fun {T} h2 hTB => by
      have hsd := Finset.card_sdiff_add_card_inter (goodSet G ∩ T) ({u} : Finset V)
      have hle1 : ((goodSet G ∩ T) ∩ {u}).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
      have hsub : (goodSet G ∩ T) \ {u} ⊆ goodSet G ∩ B1s.erase u := fun x hx => by
        rcases Finset.mem_sdiff.1 hx with ⟨hx1, hxu⟩
        exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx1).1, Finset.mem_erase.2 ⟨by simpa using hxu, hTB (Finset.mem_inter.1 hx1).2⟩⟩
      exact (by omega : 1 ≤ ((goodSet G ∩ T) \ {u}).card).trans (Finset.card_le_card hsub)
  by_cases h12e : ¬ G.Adj W.u₁ W.u₂
  · exact hdrop1 (hnonadj_B1s W hz_n h12 h13 h23 h31 hB2 he_B1s h12e) Finset.sdiff_subset
  by_cases h23e : ¬ G.Adj W.u₂ W.u₃
  · have hBeq2 : W.rot.B₁ ∪ (Finset.univ \ (W.rot.B₁ ∪ {W.rot.w₁} ∪ W.rot.K₁ ∪ W.rot.K₂ ∪ W.rot.K₃ ∪ {z})) = B1s := by
      ext x; simp only [WMDecompG.rot, B1s, D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_singleton, true_and, hw12]; tauto
    exact hdrop1 (hnonadj_B1s W.rot (hz_n.trans (finset_triple_rot _ _ _)) h23 h12.symm h13.symm h31 hB2 (by rwa [hBeq2]) h23e) (by rw [hBeq2]; exact Finset.sdiff_subset)
  by_cases h31e : ¬ G.Adj W.u₃ W.u₁
  · have hBeq3 : W.rot.rot.B₁ ∪ (Finset.univ \ (W.rot.rot.B₁ ∪ {W.rot.rot.w₁} ∪ W.rot.rot.K₁ ∪ W.rot.rot.K₂ ∪ W.rot.rot.K₃ ∪ {z})) = B1s := by
      ext x; simp only [WMDecompG.rot, B1s, D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_singleton, true_and, hw12, hw23]; tauto
    exact hdrop1 (hnonadj_B1s W.rot.rot (hz_n.trans ((finset_triple_rot _ _ _).trans (finset_triple_rot _ _ _))) h13.symm h23.symm h12 h31 hB2 (by rwa [hBeq3]) h31e) (by rw [hBeq3]; exact Finset.sdiff_subset)
  push Not at h12e h23e h31e
  have hg_u1_t2 : ∀ {c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃),
      G.neighborFinset z = {c₁, c₂, c₃} → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      3 ≤ R.B₁.card → R.B₂.card = 1 →
      G.Adj R.u₁ R.u₂ → G.Adj R.u₁ R.u₃ → G.Adj R.u₂ R.u₃ →
      IsGoodVertex G R.u₁ := by
    intro c₁ c₂ c₃ R hzn h12' h13' h23' h31' hB2' ha12 ha13 ha23
    obtain ⟨_, hw12', hw23', hu12', hu13', hu23', _, _, _, _, _, _, _, _, _⟩ :=
      branch_edge_count_type2 R hzn h12' h13' h23' h31' hB2'
    have hcz1 : G.Adj c₁ z := ((SimpleGraph.mem_neighborFinset G z c₁).1 (hzn.symm ▸ by simp)).symm
    have hcz2 : G.Adj c₂ z := ((SimpleGraph.mem_neighborFinset G z c₂).1 (hzn.symm ▸ by simp)).symm
    obtain ⟨t₁, ht1K, hu1t1, q₁, hq1p, ht1q, hq1i⟩ := (path_in_branch_hitting_neighbor h3
      (disjoint_ne R.hB12 R.hu₁ R.hw₁) (not_mem_of_eq_mem R.hzB₁ R.hu₁).symm (not_mem_of_eq_mem R.hzB₂ R.hw₁).symm
      (fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₁) (fun h => Finset.disjoint_left.1 R.hK₁B₂ h R.hw₁)
      R.hzK₁ R.hK₁_a R.hbound₁ R.hp₁_path R.ha₁_p₁ R.hp₁_in).2
    obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₂) R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
    let p3c : G.Walk R.u₃ R.w₁ := R.p₃.copy rfl (hw12'.trans hw23').symm
    have hp3cp : p3c.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact R.hp₃_path.support_nodup
    have hp3ci : ∀ x ∈ p3c.support, x = R.u₃ ∨ x = R.w₁ ∨ x ∈ R.K₃ := fun x hx => by
      rw [Walk.support_copy] at hx; rcases R.hp₃_in x hx with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl ((hw12'.trans hw23') ▸ h)); exact Or.inr (Or.inr h)]
    exact good_u1_of_K3_branches hu12' hu13' hu23' ha12 ha13 ha23 hcz1 hcz2 h12'
      R.hK₁_a R.hK₂_a ht1K hu1t1 R.hzK₁ R.hzK₂ R.hzK₃ R.hK12 R.hK13 R.hK23
      R.hK₁B₂ R.hK₂B₂ R.hK₃B₂ R.hzB₂
      (fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₁) (fun h => Finset.disjoint_left.1 R.hK₂B₁ h R.hu₁)
      (fun h => Finset.disjoint_left.1 R.hK₃B₁ h R.hu₁) (fun h => Finset.disjoint_left.1 R.hB12 R.hu₁ h) (not_mem_of_eq_mem R.hzB₁ R.hu₁).symm
      (fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₂) (fun h => Finset.disjoint_left.1 R.hK₂B₁ h R.hu₂)
      (fun h => Finset.disjoint_left.1 R.hK₃B₁ h R.hu₂) (fun h => Finset.disjoint_left.1 R.hB12 R.hu₂ h) (not_mem_of_eq_mem R.hzB₁ R.hu₂).symm
      (fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₃) (fun h => Finset.disjoint_left.1 R.hK₂B₁ h R.hu₃)
      (fun h => Finset.disjoint_left.1 R.hK₃B₁ h R.hu₃) (fun h => Finset.disjoint_left.1 R.hB12 R.hu₃ h) (not_mem_of_eq_mem R.hzB₁ R.hu₃).symm
      R.hw₁ R.hw₁ q₁ hq1p ht1q hq1i .nil (by rw [Walk.isPath_def]; simp) (fun x hx => by simp at hx; exact hx ▸ R.hw₁)
      p3c hp3cp hp3ci q2u hq2up hq2ui
  have hgu1 := hg_u1_t2 W hz_n h12 h13 h23 h31 hB2 h12e h31e.symm h23e
  have hgu2 := hg_u1_t2 W.rot (hz_n.trans (finset_triple_rot _ _ _)) h23 h12.symm h13.symm h31 hB2 h23e h12e.symm h31e
  have hgu3 := hg_u1_t2 W.rot.rot (hz_n.trans ((finset_triple_rot _ _ _).trans (finset_triple_rot _ _ _))) h13.symm h23.symm h12 h31 hB2 h31e h23e.symm h12e
  have h3sub : ({W.u₁, W.u₂, W.u₃} : Finset V) ⊆ goodSet G ∩ {W.u₁, W.u₂, W.u₃} := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgu1, by simp⟩
    · exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgu2, by simp⟩
    · exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgu3, by simp⟩
  have hc3 : ({W.u₁, W.u₂, W.u₃} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
  exact hdrop1 (T := ({W.u₁, W.u₂, W.u₃} : Finset V)) (by have := hc3 ▸ Finset.card_le_card h3sub; omega) (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> [exact Finset.mem_union_left _ W.hu₁; exact Finset.mem_union_left _ W.hu₂; exact Finset.mem_union_left _ W.hu₃])


/-- Pure combinatorial dispatch for Type II when some branch has `dᵢ = -1`. -/
lemma t2_di_neg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {B1s Wnb Ki Kj Kk : Finset V} {ui uj uk w₁ : V} {d₀ di dj dk : ℤ} {s : ℕ}
    (hdi : di = -1) (hd0 : 0 ≤ d₀) (hdj : -1 ≤ dj) (hdk : -1 ≤ dk)
    (hw_nB1s : w₁ ∉ B1s)
    (hKij : Disjoint Ki Kj) (hKik : Disjoint Ki Kk)
    (hDi : Disjoint B1s Ki) (hDj : Disjoint B1s Kj) (hDk : Disjoint B1s Kk)
    (huij : ui ≠ uj) (huik : ui ≠ uk) (hui : ui ∈ B1s) (huj : uj ∈ B1s) (huk : uk ∈ B1s)
    (hwKi : w₁ ∉ Ki) (hwKj : w₁ ∉ Kj) (hwKk : w₁ ∉ Kk)
    (h4i : 4 ≤ (goodSet G ∩ (Ki ∪ {ui, w₁})).card)
    (h4_F_F : ∀ {A B : Finset V} {ua ub : V}, Disjoint A B → ua ≠ ub → ua ∈ B1s → ub ∈ B1s →
      Disjoint B1s A → Disjoint B1s B → w₁ ∉ A → w₁ ∉ B →
      4 ≤ (goodSet G ∩ (A ∪ {ua, w₁})).card → 4 ≤ (goodSet G ∩ (B ∪ {ub, w₁})).card → 5 ≤ (goodSet G).card)
    (h4_F_K : ∀ {A B : Finset V} {ua : V}, Disjoint A B → ua ∈ B1s → Disjoint B1s B → w₁ ∉ B →
      4 ≤ (goodSet G ∩ (A ∪ {ua, w₁})).card → 1 ≤ (goodSet G ∩ B).card → 5 ≤ (goodSet G).card)
    (h4_B1s_F : ∀ {A : Finset V} {ua : V}, Disjoint B1s A →
      4 ≤ (goodSet G ∩ B1s).card → 4 ≤ (goodSet G ∩ (A ∪ {ua, w₁})).card → 5 ≤ (goodSet G).card)
    (hS0_has_nb : (s ≥ 1 ∨ Wnb.Nonempty) → ∃ x ∈ B1s, G.Adj w₁ x)
    (hno_nb_eq : ¬ (s ≥ 1 ∨ Wnb.Nonempty) → s = 0 ∧ Wnb = ∅)
    (hd01_4 : d₀ = 1 → s = 0 → Wnb = ∅ → 4 ≤ (goodSet G ∩ B1s).card)
    (hnj : dj = -1 → 4 ≤ (goodSet G ∩ (Kj ∪ {uj, w₁})).card)
    (hnk : dk = -1 → 4 ≤ (goodSet G ∩ (Kk ∪ {uk, w₁})).card)
    (hzj : dj = 0 → 4 ≤ (goodSet G ∩ (Kj ∪ {uj, w₁})).card ∨ 1 ≤ (goodSet G ∩ Kj).card)
    (hzk : dk = 0 → 4 ≤ (goodSet G ∩ (Kk ∪ {uk, w₁})).card ∨ 1 ≤ (goodSet G ∩ Kk).card)
    (hoj : dj = 1 → ¬ G.Adj uj w₁ → (∃ x ∈ B1s, G.Adj w₁ x) → 1 ≤ (goodSet G ∩ Kj).card)
    (hok : dk = 1 → ¬ G.Adj uk w₁ → (∃ x ∈ B1s, G.Adj w₁ x) → 1 ≤ (goodSet G ∩ Kk).card)
    (hS0j : d₀ = 0 → ¬ G.Adj uj w₁ → 2 ≤ (goodSet G ∩ B1s.erase uj).card)
    (hS0k : d₀ = 0 → ¬ G.Adj uk w₁ → 2 ≤ (goodSet G ∩ B1s.erase uk).card)
    (hS0i : d₀ = 0 → ¬ G.Adj ui w₁ → 2 ≤ (goodSet G ∩ B1s.erase ui).card)
    (hB2i : d₀ = 2 → s = 0 → Wnb = ∅ → 1 ≤ (goodSet G ∩ B1s.erase ui).card)
    (hsum' : d₀ + di + dj + dk ≤ 3 - (s : ℤ))
    (hsj : G.Adj uj w₁ → 1 ≤ s)
    (hsk : G.Adj uk w₁ → 1 ≤ s)
    (hs3_imp : G.Adj ui w₁ → G.Adj uj w₁ → G.Adj uk w₁ → s = 3)
    (hs2_imp : G.Adj uj w₁ → G.Adj uk w₁ → 2 ≤ s) :
    5 ≤ (goodSet G).card := by
  by_cases hjn : dj = -1; · exact h4_F_F hKij huij hui huj hDi hDj hwKi hwKj h4i (hnj hjn)
  by_cases hkn : dk = -1; · exact h4_F_F hKik huik hui huk hDi hDk hwKi hwKk h4i (hnk hkn)
  by_cases hjz : dj = 0
  · rcases hzj hjz with h4j | h1j
    · exact h4_F_F hKij huij hui huj hDi hDj hwKi hwKj h4i h4j
    · exact h4_F_K hKij hui hDj hwKj h4i h1j
  by_cases hkz : dk = 0
  · rcases hzk hkz with h4k | h1k
    · exact h4_F_F hKik huik hui huk hDi hDk hwKi hwKk h4i h4k
    · exact h4_F_K hKik hui hDk hwKk h4i h1k
  have hdj1 : 1 ≤ dj := by omega
  have hdk1 : 1 ≤ dk := by omega
  have hd0_le2 : d₀ ≤ 2 := by omega
  by_cases hd0z : d₀ = 0
  · have hover_B : ∀ {u : V}, 2 ≤ (goodSet G ∩ B1s.erase u).card → 5 ≤ (goodSet G).card := fun {u} h2B => by
      have hsub : (goodSet G ∩ B1s.erase u) ∩ (goodSet G ∩ (Ki ∪ {ui, w₁})) ⊆ {ui} := fun x hx => by
        have h1 := Finset.mem_of_mem_erase (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2
        have h2 := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with hK | h | h
        · exact (Finset.disjoint_left.1 hDi h1 hK).elim
        · exact Finset.mem_singleton.2 h
        · exact (hw_nB1s (mem_of_eq_mem h.symm h1)).elim
      have hle1 : ((goodSet G ∩ B1s.erase u) ∩ (goodSet G ∩ (Ki ∪ {ui, w₁}))).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hu := Finset.card_union_add_card_inter (goodSet G ∩ B1s.erase u) (goodSet G ∩ (Ki ∪ {ui, w₁}))
      have hleG : ((goodSet G ∩ B1s.erase u) ∪ (goodSet G ∩ (Ki ∪ {ui, w₁}))).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      omega
    by_cases hnsi : ¬ G.Adj ui w₁
    · have hd : Disjoint (goodSet G ∩ B1s.erase ui) (goodSet G ∩ (Ki ∪ {ui, w₁})) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => by
          have h1 := Finset.mem_erase.1 (Finset.mem_inter.1 hx1).2
          have h2 := (Finset.mem_inter.1 hx2).2
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with hK | h | h
          · exact Finset.disjoint_left.1 hDi h1.2 hK
          · exact h1.1 h
          · exact hw_nB1s (mem_of_eq_mem h.symm h1.2)
      have h2B := hS0i hd0z hnsi
      have hle : ((goodSet G ∩ B1s.erase ui) ∪ (goodSet G ∩ (Ki ∪ {ui, w₁}))).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      rw [Finset.card_union_of_disjoint hd] at hle; omega
    by_cases hnsj : ¬ G.Adj uj w₁; · exact hover_B (hS0j hd0z hnsj)
    by_cases hnsk : ¬ G.Adj uk w₁; · exact hover_B (hS0k hd0z hnsk)
    push Not at hnsi hnsj hnsk
    have hs3 : s = 3 := hs3_imp hnsi hnsj hnsk
    omega
  have hd0_12 : d₀ = 1 ∨ d₀ = 2 := by omega
  by_cases hnb : s ≥ 1 ∨ Wnb.Nonempty
  · have hex := hS0_has_nb hnb
    by_cases hnsj : ¬ G.Adj uj w₁
    · by_cases hjo : dj = 1
      · exact h4_F_K hKij hui hDj hwKj h4i (hoj hjo hnsj hex)
      · have hnsk : ¬ G.Adj uk w₁ := fun h => by have := hsk h; omega
        exact h4_F_K hKik hui hDk hwKk h4i (hok (by omega) hnsk hex)
    · have := hsj (Classical.not_not.1 hnsj)
      have hnsk : ¬ G.Adj uk w₁ := fun h => by have := hs2_imp (Classical.not_not.1 hnsj) h; omega
      exact h4_F_K hKik hui hDk hwKk h4i (hok (by omega) hnsk hex)
  · obtain ⟨hs0, hWnb0⟩ := hno_nb_eq hnb
    rcases hd0_12 with hd01 | hd02
    · exact h4_B1s_F hDi (hd01_4 hd01 hs0 hWnb0) h4i
    · have h1B := hB2i hd02 hs0 hWnb0
      have hd : Disjoint (goodSet G ∩ B1s.erase ui) (goodSet G ∩ (Ki ∪ {ui, w₁})) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => by
          have h1 := Finset.mem_erase.1 (Finset.mem_inter.1 hx1).2
          have h2 := (Finset.mem_inter.1 hx2).2
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with hK | h | h
          · exact Finset.disjoint_left.1 hDi h1.2 hK
          · exact h1.1 h
          · exact hw_nB1s (mem_of_eq_mem h.symm h1.2)
      have hle : ((goodSet G ∩ B1s.erase ui) ∪ (goodSet G ∩ (Ki ∪ {ui, w₁}))).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      rw [Finset.card_union_of_disjoint hd] at hle; omega

private lemma t2_pair_s0_00 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B1s Ki Kj Kk Wnb : Finset V} {ui w₁ : V}
    {d₀ dk : ℤ} {s : ℕ}
    (hKij : Disjoint Ki Kj) (hKik : Disjoint Ki Kk) (hKjk : Disjoint Kj Kk)
    (hDi : Disjoint B1s Ki) (hDj : Disjoint B1s Kj)
    (hwKi : w₁ ∉ Ki) (hwKj : w₁ ∉ Kj) (hwKk : w₁ ∉ Kk)
    (h2i : 2 ≤ (goodSet G ∩ Ki).card) (h2j : 2 ≤ (goodSet G ∩ Kj).card)
    (h2k : dk = 0 → s = 0 → 2 ≤ (goodSet G ∩ Kk).card)
    (hB2' : d₀ = 2 → s = 0 → Wnb = ∅ → 1 ≤ (goodSet G ∩ B1s.erase ui).card)
    (hsum' : d₀ + dk ≤ 3 - (s : ℤ)) (hd0 : 0 ≤ d₀) (hdk0 : 0 ≤ dk)
    (hS0_has_nb : (s ≥ 1 ∨ Wnb.Nonempty) → ∃ x ∈ B1s, G.Adj w₁ x)
    (hno_nb_eq : ¬ (s ≥ 1 ∨ Wnb.Nonempty) → s = 0 ∧ Wnb = ∅)
    (h5_w_K_sum : (∃ x ∈ B1s, G.Adj w₁ x) → ∀ {A B C : Finset V} {p q r : ℕ},
      Disjoint A B → Disjoint A C → Disjoint B C → w₁ ∉ A → w₁ ∉ B → w₁ ∉ C →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → r ≤ (goodSet G ∩ C).card →
      4 ≤ p + q + r → 5 ≤ (goodSet G).card)
    (hadd_disj : ∀ {A B : Finset V} {p q : ℕ}, Disjoint A B →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → p + q ≤ (goodSet G).card)
    (hadd_disj3 : ∀ {A B C : Finset V} {p q r : ℕ}, Disjoint A B → Disjoint A C → Disjoint B C →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → r ≤ (goodSet G ∩ C).card →
      p + q + r ≤ (goodSet G).card)
    (hd0_0_s0 : d₀ = 0 → s = 0 → Wnb = ∅ → 5 ≤ (goodSet G).card)
    (hd0_1_s0 : d₀ = 1 → s = 0 → Wnb = ∅ → 4 ≤ (goodSet G ∩ B1s).card) :
    5 ≤ (goodSet G).card := by
  by_cases hnb : s ≥ 1 ∨ Wnb.Nonempty
  · exact h5_w_K_sum (hS0_has_nb hnb) hKij hKik hKjk hwKi hwKj hwKk h2i h2j (Nat.zero_le _) (by omega)
  · obtain ⟨hs0, hWnb0⟩ := hno_nb_eq hnb
    by_cases hd0_0 : d₀ = 0
    · exact hd0_0_s0 hd0_0 hs0 hWnb0
    by_cases hd0_1 : d₀ = 1
    · have := hadd_disj hDi (hd0_1_s0 hd0_1 hs0 hWnb0) h2i; omega
    by_cases hd0_2 : d₀ = 2
    · have := hadd_disj3 (hDi.mono_left (Finset.erase_subset _ _)) (hDj.mono_left (Finset.erase_subset _ _)) hKij
        (hB2' hd0_2 hs0 hWnb0) h2i h2j; omega
    · have hdk_z : dk = 0 := by omega
      have := hadd_disj3 hKij hKik hKjk h2i h2j (h2k hdk_z hs0); omega

private lemma t2_dispatch {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {B1s K₁ K₂ K₃ Wnb : Finset V} {u₁ u₂ u₃ w₁ : V}
    {d₀ d₁ d₂ d₃ : ℤ} {s : ℕ}
    (hd0 : 0 ≤ d₀) (hd1 : 0 ≤ d₁) (hd2 : 0 ≤ d₂) (hd3 : 0 ≤ d₃)
    (hsum_le : d₀ + d₁ + d₂ + d₃ ≤ 3 - (s : ℤ))
    (hs_def : s = (if G.Adj u₁ w₁ then 1 else 0) + (if G.Adj u₂ w₁ then 1 else 0) + (if G.Adj u₃ w₁ then 1 else 0))
    (hs_lt3 : s ≤ 2)
    (hK12 : Disjoint K₁ K₂) (hK13 : Disjoint K₁ K₃) (hK23 : Disjoint K₂ K₃)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (hu1 : u₁ ∈ B1s) (hu2 : u₂ ∈ B1s) (hu3 : u₃ ∈ B1s)
    (hDK₁ : Disjoint B1s K₁) (hDK₂ : Disjoint B1s K₂) (hDK₃ : Disjoint B1s K₃)
    (hw_nB1s : w₁ ∉ B1s) (hwK1 : w₁ ∉ K₁) (hwK2 : w₁ ∉ K₂) (hwK3 : w₁ ∉ K₃)
    (hS0_has_nb : (s ≥ 1 ∨ Wnb.Nonempty) → ∃ x ∈ B1s, G.Adj w₁ x)
    (hno_nb_eq : ¬ (s ≥ 1 ∨ Wnb.Nonempty) → s = 0 ∧ Wnb = ∅)
    (hd0_0_s0 : d₀ = 0 → s = 0 → Wnb = ∅ → 5 ≤ (goodSet G).card)
    (hd0_1_s0 : d₀ = 1 → s = 0 → Wnb = ∅ → 4 ≤ (goodSet G ∩ B1s).card)
    (hq0_1 : d₁ = 0 → 4 ≤ (goodSet G ∩ (K₁ ∪ {u₁, w₁})).card ∨ 1 ≤ (goodSet G ∩ K₁).card)
    (hq0_2 : d₂ = 0 → 4 ≤ (goodSet G ∩ (K₂ ∪ {u₂, w₁})).card ∨ 1 ≤ (goodSet G ∩ K₂).card)
    (hq0_3 : d₃ = 0 → 4 ≤ (goodSet G ∩ (K₃ ∪ {u₃, w₁})).card ∨ 1 ≤ (goodSet G ∩ K₃).card)
    (hq0s_1 : d₁ = 0 → ¬ G.Adj u₁ w₁ → 2 ≤ (goodSet G ∩ K₁).card)
    (hq0s_2 : d₂ = 0 → ¬ G.Adj u₂ w₁ → 2 ≤ (goodSet G ∩ K₂).card)
    (hq0s_3 : d₃ = 0 → ¬ G.Adj u₃ w₁ → 2 ≤ (goodSet G ∩ K₃).card)
    (hq1s_1 : d₁ = 1 → ¬ G.Adj u₁ w₁ → (∃ x ∈ B1s, G.Adj w₁ x) → 1 ≤ (goodSet G ∩ K₁).card)
    (hq1s_2 : d₂ = 1 → ¬ G.Adj u₂ w₁ → (∃ x ∈ B1s, G.Adj w₁ x) → 1 ≤ (goodSet G ∩ K₂).card)
    (hq1s_3 : d₃ = 1 → ¬ G.Adj u₃ w₁ → (∃ x ∈ B1s, G.Adj w₁ x) → 1 ≤ (goodSet G ∩ K₃).card)
    (hS0e1 : d₀ = 0 → ¬ G.Adj u₁ w₁ → 2 ≤ (goodSet G ∩ B1s.erase u₁).card)
    (hS0e2 : d₀ = 0 → ¬ G.Adj u₂ w₁ → 2 ≤ (goodSet G ∩ B1s.erase u₂).card)
    (hS0e3 : d₀ = 0 → ¬ G.Adj u₃ w₁ → 2 ≤ (goodSet G ∩ B1s.erase u₃).card)
    (hB1s_d2_s0 : d₀ = 2 → s = 0 → Wnb = ∅ → ∀ u, u ∈ ({u₁, u₂, u₃} : Finset V) → 1 ≤ (goodSet G ∩ B1s.erase u).card)
    (hadd_disj : ∀ {A B : Finset V} {p q : ℕ}, Disjoint A B →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → p + q ≤ (goodSet G).card)
    (hadd_disj3 : ∀ {A B C : Finset V} {p q r : ℕ}, Disjoint A B → Disjoint A C → Disjoint B C →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → r ≤ (goodSet G ∩ C).card →
      p + q + r ≤ (goodSet G).card)
    (h5_w_K_sum : (∃ x ∈ B1s, G.Adj w₁ x) → ∀ {A B C : Finset V} {p q r : ℕ},
      Disjoint A B → Disjoint A C → Disjoint B C → w₁ ∉ A → w₁ ∉ B → w₁ ∉ C →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → r ≤ (goodSet G ∩ C).card →
      4 ≤ p + q + r → 5 ≤ (goodSet G).card)
    (h1_all : ∀ {Ki Kj Kk : Finset V} {ui uj uk : V},
      Disjoint Ki Kj → Disjoint Ki Kk → Disjoint Kj Kk →
      ui ≠ uj → ui ≠ uk → uj ≠ uk → ui ∈ B1s → uj ∈ B1s → uk ∈ B1s →
      Disjoint B1s Ki → Disjoint B1s Kj → Disjoint B1s Kk →
      w₁ ∉ Ki → w₁ ∉ Kj → w₁ ∉ Kk →
      (4 ≤ (goodSet G ∩ (Ki ∪ {ui, w₁})).card ∨ 1 ≤ (goodSet G ∩ Ki).card) →
      (4 ≤ (goodSet G ∩ (Kj ∪ {uj, w₁})).card ∨ 1 ≤ (goodSet G ∩ Kj).card) →
      (4 ≤ (goodSet G ∩ (Kk ∪ {uk, w₁})).card ∨ 1 ≤ (goodSet G ∩ Kk).card) →
      (∃ x ∈ B1s, G.Adj w₁ x) →
      (2 ≤ (goodSet G ∩ Ki).card ∨ 2 ≤ (goodSet G ∩ Kj).card ∨ 2 ≤ (goodSet G ∩ Kk).card ∨
       ∃ u, 2 ≤ (goodSet G ∩ B1s.erase u).card) →
      5 ≤ (goodSet G).card) :
    5 ≤ (goodSet G).card := by
  have hs_1 : G.Adj u₁ w₁ → 1 ≤ s := fun h => by rw [hs_def, ite_eq_left h]; omega
  have hs_2 : G.Adj u₂ w₁ → 1 ≤ s := fun h => by rw [hs_def, ite_eq_left h]; omega
  have hs_3 : G.Adj u₃ w₁ → 1 ≤ s := fun h => by rw [hs_def, ite_eq_left h]; omega
  have hget_branch : ∀ {di : ℤ} {Ki : Finset V} {ui : V},
      (∃ x ∈ B1s, G.Adj w₁ x) →
      di = 0 ∨ (di = 1 ∧ ¬ G.Adj ui w₁) →
      (di = 0 → 4 ≤ (goodSet G ∩ (Ki ∪ {ui, w₁})).card ∨ 1 ≤ (goodSet G ∩ Ki).card) →
      (di = 1 → ¬ G.Adj ui w₁ → (∃ x ∈ B1s, G.Adj w₁ x) → 1 ≤ (goodSet G ∩ Ki).card) →
      4 ≤ (goodSet G ∩ (Ki ∪ {ui, w₁})).card ∨ 1 ≤ (goodSet G ∩ Ki).card := by
    intro di Ki ui hex h h0 h1
    rcases h with h | ⟨h, hns⟩
    · exact h0 h
    · exact Or.inr (h1 h hns hex)
  by_cases hd0_0 : d₀ = 0
  · by_cases hnb : s ≥ 1 ∨ Wnb.Nonempty
    · have hex := hS0_has_nb hnb
      have hB_bonus : ∃ u, 2 ≤ (goodSet G ∩ B1s.erase u).card := by
        by_cases h1 : ¬ G.Adj u₁ w₁; · exact ⟨u₁, hS0e1 hd0_0 h1⟩
        by_cases h2 : ¬ G.Adj u₂ w₁; · exact ⟨u₂, hS0e2 hd0_0 h2⟩
        by_cases h3a : ¬ G.Adj u₃ w₁; · exact ⟨u₃, hS0e3 hd0_0 h3a⟩
        push Not at h1 h2 h3a; rw [hs_def, ite_eq_left h1, ite_eq_left h2, ite_eq_left h3a] at hs_lt3; omega
      by_cases hz01 : d₁ = 0 ∧ ¬ G.Adj u₁ w₁
      · exact h5_w_K_sum hex (hDK₁.mono_left (Finset.erase_subset _ _)) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
          (fun h => hw_nB1s (Finset.mem_of_mem_erase h)) hwK1 (Finset.notMem_empty _)
          (hS0e1 hd0_0 hz01.2) (hq0s_1 hz01.1 hz01.2) (Nat.zero_le _) (by omega)
      by_cases hz02 : d₂ = 0 ∧ ¬ G.Adj u₂ w₁
      · exact h5_w_K_sum hex (hDK₂.mono_left (Finset.erase_subset _ _)) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
          (fun h => hw_nB1s (Finset.mem_of_mem_erase h)) hwK2 (Finset.notMem_empty _)
          (hS0e2 hd0_0 hz02.2) (hq0s_2 hz02.1 hz02.2) (Nat.zero_le _) (by omega)
      by_cases hz03 : d₃ = 0 ∧ ¬ G.Adj u₃ w₁
      · exact h5_w_K_sum hex (hDK₃.mono_left (Finset.erase_subset _ _)) (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
          (fun h => hw_nB1s (Finset.mem_of_mem_erase h)) hwK3 (Finset.notMem_empty _)
          (hS0e3 hd0_0 hz03.2) (hq0s_3 hz03.1 hz03.2) (Nat.zero_le _) (by omega)
      have hg1 : 4 ≤ (goodSet G ∩ (K₁ ∪ {u₁, w₁})).card ∨ 1 ≤ (goodSet G ∩ K₁).card :=
        hget_branch hex (by by_cases ha1 : G.Adj u₁ w₁ <;> by_cases ha2 : G.Adj u₂ w₁ <;> by_cases ha3 : G.Adj u₃ w₁ <;> (simp only [hs_def, ha1, ha2, ha3, ite_true, ite_false] at hsum_le; simp only [ha1, ha2, ha3, not_true_eq_false, not_false_eq_true, and_false, and_true] at hz01 hz02 hz03; simp only [ha1, not_true_eq_false, not_false_eq_true, and_false, and_true]; omega)) hq0_1 hq1s_1
      have hg2 : 4 ≤ (goodSet G ∩ (K₂ ∪ {u₂, w₁})).card ∨ 1 ≤ (goodSet G ∩ K₂).card :=
        hget_branch hex (by by_cases ha1 : G.Adj u₁ w₁ <;> by_cases ha2 : G.Adj u₂ w₁ <;> by_cases ha3 : G.Adj u₃ w₁ <;> (simp only [hs_def, ha1, ha2, ha3, ite_true, ite_false] at hsum_le; simp only [ha1, ha2, ha3, not_true_eq_false, not_false_eq_true, and_false, and_true] at hz01 hz02 hz03; simp only [ha2, not_true_eq_false, not_false_eq_true, and_false, and_true]; omega)) hq0_2 hq1s_2
      have hg3 : 4 ≤ (goodSet G ∩ (K₃ ∪ {u₃, w₁})).card ∨ 1 ≤ (goodSet G ∩ K₃).card :=
        hget_branch hex (by by_cases ha1 : G.Adj u₁ w₁ <;> by_cases ha2 : G.Adj u₂ w₁ <;> by_cases ha3 : G.Adj u₃ w₁ <;> (simp only [hs_def, ha1, ha2, ha3, ite_true, ite_false] at hsum_le; simp only [ha1, ha2, ha3, not_true_eq_false, not_false_eq_true, and_false, and_true] at hz01 hz02 hz03; simp only [ha3, not_true_eq_false, not_false_eq_true, and_false, and_true]; omega)) hq0_3 hq1s_3
      exact h1_all hK12 hK13 hK23 hu12 hu13 hu23 hu1 hu2 hu3 hDK₁ hDK₂ hDK₃ hwK1 hwK2 hwK3 hg1 hg2 hg3 hex (Or.inr (Or.inr (Or.inr hB_bonus)))
    · obtain ⟨hs0, hWnb0⟩ := hno_nb_eq hnb
      exact hd0_0_s0 hd0_0 hs0 hWnb0
  by_cases hd0_1 : d₀ = 1
  · by_cases hnb : s ≥ 1 ∨ Wnb.Nonempty
    · have hex := hS0_has_nb hnb
      by_cases h12_0 : (d₁ = 0 ∧ ¬ G.Adj u₁ w₁) ∧ (d₂ = 0 ∧ ¬ G.Adj u₂ w₁)
      · exact h5_w_K_sum hex hK12 hK13 hK23 hwK1 hwK2 hwK3 (hq0s_1 h12_0.1.1 h12_0.1.2) (hq0s_2 h12_0.2.1 h12_0.2.2) (Nat.zero_le _) (by omega)
      by_cases h13_0 : (d₁ = 0 ∧ ¬ G.Adj u₁ w₁) ∧ (d₃ = 0 ∧ ¬ G.Adj u₃ w₁)
      · exact h5_w_K_sum hex hK13 hK12 hK23.symm hwK1 hwK3 hwK2 (hq0s_1 h13_0.1.1 h13_0.1.2) (hq0s_3 h13_0.2.1 h13_0.2.2) (Nat.zero_le _) (by omega)
      by_cases h23_0 : (d₂ = 0 ∧ ¬ G.Adj u₂ w₁) ∧ (d₃ = 0 ∧ ¬ G.Adj u₃ w₁)
      · exact h5_w_K_sum hex hK23 hK12.symm hK13.symm hwK2 hwK3 hwK1 (hq0s_2 h23_0.1.1 h23_0.1.2) (hq0s_3 h23_0.2.1 h23_0.2.2) (Nat.zero_le _) (by omega)
      have hg1 : 4 ≤ (goodSet G ∩ (K₁ ∪ {u₁, w₁})).card ∨ 1 ≤ (goodSet G ∩ K₁).card :=
        hget_branch hex (by by_cases ha1 : G.Adj u₁ w₁ <;> by_cases ha2 : G.Adj u₂ w₁ <;> by_cases ha3 : G.Adj u₃ w₁ <;> (simp only [hs_def, ha1, ha2, ha3, ite_true, ite_false] at hsum_le; simp only [ha1, ha2, ha3, not_true_eq_false, not_false_eq_true, and_false, and_true] at h12_0 h13_0 h23_0; simp only [ha1, not_true_eq_false, not_false_eq_true, and_false, and_true]; omega)) hq0_1 hq1s_1
      have hg2 : 4 ≤ (goodSet G ∩ (K₂ ∪ {u₂, w₁})).card ∨ 1 ≤ (goodSet G ∩ K₂).card :=
        hget_branch hex (by by_cases ha1 : G.Adj u₁ w₁ <;> by_cases ha2 : G.Adj u₂ w₁ <;> by_cases ha3 : G.Adj u₃ w₁ <;> (simp only [hs_def, ha1, ha2, ha3, ite_true, ite_false] at hsum_le; simp only [ha1, ha2, ha3, not_true_eq_false, not_false_eq_true, and_false, and_true] at h12_0 h13_0 h23_0; simp only [ha2, not_true_eq_false, not_false_eq_true, and_false, and_true]; omega)) hq0_2 hq1s_2
      have hg3 : 4 ≤ (goodSet G ∩ (K₃ ∪ {u₃, w₁})).card ∨ 1 ≤ (goodSet G ∩ K₃).card :=
        hget_branch hex (by by_cases ha1 : G.Adj u₁ w₁ <;> by_cases ha2 : G.Adj u₂ w₁ <;> by_cases ha3 : G.Adj u₃ w₁ <;> (simp only [hs_def, ha1, ha2, ha3, ite_true, ite_false] at hsum_le; simp only [ha1, ha2, ha3, not_true_eq_false, not_false_eq_true, and_false, and_true] at h12_0 h13_0 h23_0; simp only [ha3, not_true_eq_false, not_false_eq_true, and_false, and_true]; omega)) hq0_3 hq1s_3
      have hbonus : 2 ≤ (goodSet G ∩ K₁).card ∨ 2 ≤ (goodSet G ∩ K₂).card ∨ 2 ≤ (goodSet G ∩ K₃).card := by
        by_cases h1 : d₁ = 0 ∧ ¬ G.Adj u₁ w₁; · exact Or.inl (hq0s_1 h1.1 h1.2)
        by_cases h2 : d₂ = 0 ∧ ¬ G.Adj u₂ w₁; · exact Or.inr (Or.inl (hq0s_2 h2.1 h2.2))
        by_cases h3a : d₃ = 0 ∧ ¬ G.Adj u₃ w₁; · exact Or.inr (Or.inr (hq0s_3 h3a.1 h3a.2))
        by_cases ha1 : G.Adj u₁ w₁ <;> by_cases ha2 : G.Adj u₂ w₁ <;> by_cases ha3 : G.Adj u₃ w₁ <;> (simp only [hs_def, ha1, ha2, ha3, ite_true, ite_false] at hsum_le; simp only [ha1, ha2, ha3, not_true_eq_false, not_false_eq_true, and_false, and_true] at h1 h2 h3a; omega)
      exact h1_all hK12 hK13 hK23 hu12 hu13 hu23 hu1 hu2 hu3 hDK₁ hDK₂ hDK₃ hwK1 hwK2 hwK3 hg1 hg2 hg3 hex (hbonus.imp id (fun h => h.imp id Or.inl))
    · obtain ⟨hs0, hWnb0⟩ := hno_nb_eq hnb
      have h4B := hd0_1_s0 hd0_1 hs0 hWnb0
      have hns1 : ¬ G.Adj u₁ w₁ := fun h => by have := hs_1 h; omega
      have hns2 : ¬ G.Adj u₂ w₁ := fun h => by have := hs_2 h; omega
      have hns3 : ¬ G.Adj u₃ w₁ := fun h => by have := hs_3 h; omega
      by_cases h1z : d₁ = 0; · have := hadd_disj hDK₁ h4B (hq0s_1 h1z hns1); omega
      by_cases h2z : d₂ = 0; · have := hadd_disj hDK₂ h4B (hq0s_2 h2z hns2); omega
      by_cases h3z : d₃ = 0; · have := hadd_disj hDK₃ h4B (hq0s_3 h3z hns3); omega
      omega
  by_cases hd0_2 : d₀ = 2
  · by_cases h12_0 : (d₁ = 0 ∧ ¬ G.Adj u₁ w₁) ∧ (d₂ = 0 ∧ ¬ G.Adj u₂ w₁)
    · exact t2_pair_s0_00 hK12 hK13 hK23 hDK₁ hDK₂ hwK1 hwK2 hwK3
        (hq0s_1 h12_0.1.1 h12_0.1.2) (hq0s_2 h12_0.2.1 h12_0.2.2)
        (fun hdk hs0 => hq0s_3 hdk (fun h => by have := hs_3 h; omega))
        (fun h1 h2 h3' => hB1s_d2_s0 h1 h2 h3' u₁ (by simp))
        (by omega) hd0 hd3 hS0_has_nb hno_nb_eq h5_w_K_sum hadd_disj hadd_disj3 hd0_0_s0 hd0_1_s0
    by_cases h13_0 : (d₁ = 0 ∧ ¬ G.Adj u₁ w₁) ∧ (d₃ = 0 ∧ ¬ G.Adj u₃ w₁)
    · exact t2_pair_s0_00 hK13 hK12 hK23.symm hDK₁ hDK₃ hwK1 hwK3 hwK2
        (hq0s_1 h13_0.1.1 h13_0.1.2) (hq0s_3 h13_0.2.1 h13_0.2.2)
        (fun hdk hs0 => hq0s_2 hdk (fun h => by have := hs_2 h; omega))
        (fun h1 h2 h3' => hB1s_d2_s0 h1 h2 h3' u₁ (by simp))
        (by omega) hd0 hd2 hS0_has_nb hno_nb_eq h5_w_K_sum hadd_disj hadd_disj3 hd0_0_s0 hd0_1_s0
    by_cases h23_0 : (d₂ = 0 ∧ ¬ G.Adj u₂ w₁) ∧ (d₃ = 0 ∧ ¬ G.Adj u₃ w₁)
    · exact t2_pair_s0_00 hK23 hK12.symm hK13.symm hDK₂ hDK₃ hwK2 hwK3 hwK1
        (hq0s_2 h23_0.1.1 h23_0.1.2) (hq0s_3 h23_0.2.1 h23_0.2.2)
        (fun hdk hs0 => hq0s_1 hdk (fun h => by have := hs_1 h; omega))
        (fun h1 h2 h3' => hB1s_d2_s0 h1 h2 h3' u₂ (by simp))
        (by omega) hd0 hd1 hS0_has_nb hno_nb_eq h5_w_K_sum hadd_disj hadd_disj3 hd0_0_s0 hd0_1_s0
    by_cases ha1 : G.Adj u₁ w₁ <;> by_cases ha2 : G.Adj u₂ w₁ <;> by_cases ha3 : G.Adj u₃ w₁ <;> (simp only [hs_def, ha1, ha2, ha3, ite_true, ite_false] at hsum_le; simp only [ha1, ha2, ha3, not_true_eq_false, not_false_eq_true, and_false, and_true] at h12_0 h13_0 h23_0; omega)
  · have hs0 : s = 0 := by omega
    have hns1 : ¬ G.Adj u₁ w₁ := fun h => by have := hs_1 h; omega
    have hns2 : ¬ G.Adj u₂ w₁ := fun h => by have := hs_2 h; omega
    have hns3 : ¬ G.Adj u₃ w₁ := fun h => by have := hs_3 h; omega
    have := hadd_disj3 hK12 hK13 hK23 (hq0s_1 (by omega) hns1) (hq0s_2 (by omega) hns2) (hq0s_3 (by omega) hns3); omega

set_option maxHeartbeats 2000000 in
/-- Type II (`3 ≤ B₁.card`, `B₂ = {w}`): proves `5 ≤ (goodSet G).card` for `e ∈ {2n - 2, 2n - 1}`. -/
lemma subcase_type2 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n)
    (he : G.edgeFinset.card = 2 * Fintype.card V - 2 ∨ G.edgeFinset.card = 2 * Fintype.card V - 1)
    {z a₁ a₂ a₃ : V} (hz_n : G.neighborFinset z = {a₁, a₂, a₃})
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (W : WMDecompG G z a₁ a₂ a₃) (h31 : 3 ≤ W.B₁.card) (hB2 : W.B₂.card = 1) :
    5 ≤ (goodSet G).card := by
  have haz1 : G.Adj a₁ z := ((SimpleGraph.mem_neighborFinset G z a₁).1 (hz_n.symm ▸ by simp)).symm
  have haz2 : G.Adj a₂ z := ((SimpleGraph.mem_neighborFinset G z a₂).1 (hz_n.symm ▸ by simp)).symm
  have haz3 : G.Adj a₃ z := ((SimpleGraph.mem_neighborFinset G z a₃).1 (hz_n.symm ▸ by simp)).symm
  obtain ⟨hB2_eq, hw12, hw23, hu12, hu13, hu23, hBD, hw_nB1s, hz_nB1s, hDK₁, hDK₂, hDK₃, hbound_B1s, hcv, hec⟩ :=
    branch_edge_count_type2 W hz_n h12 h13 h23 h31 hB2
  let D : Finset V := Finset.univ \ (W.B₁ ∪ {W.w₁} ∪ W.K₁ ∪ W.K₂ ∪ W.K₃ ∪ {z})
  let B1s : Finset V := W.B₁ ∪ D
  let S0 : Finset V := B1s ∪ {W.w₁}
  let F₁ : Finset V := W.K₁ ∪ {W.u₁, W.w₁}
  let F₂ : Finset V := W.K₂ ∪ {W.u₂, W.w₁}
  let F₃ : Finset V := W.K₃ ∪ {W.u₃, W.w₁}
  let s₁ : ℕ := if G.Adj W.u₁ W.w₁ then 1 else 0
  let s₂ : ℕ := if G.Adj W.u₂ W.w₁ then 1 else 0
  let s₃ : ℕ := if G.Adj W.u₃ W.w₁ then 1 else 0
  let s : ℕ := s₁ + s₂ + s₃
  let d₀ : ℤ := 2 * (B1s.card : ℤ) - 1 - (edgesIn G S0).card
  let d₁ : ℤ := 2 * (W.K₁.card : ℤ) + 1 - (edgesIn G F₁).card
  let d₂ : ℤ := 2 * (W.K₂.card : ℤ) + 1 - (edgesIn G F₂).card
  let d₃ : ℤ := 2 * (W.K₃.card : ℤ) + 1 - (edgesIn G F₃).card
  have hB1_2 : IsTwoConnectedSet G W.B₁ := (W.hB₁_shape.resolve_left fun h => by omega).1
  have hB1s_ge3 : 3 ≤ B1s.card := h31.trans (Finset.card_le_card Finset.subset_union_left)
  have hS0_c : S0.card = B1s.card + 1 := by
    rw [show S0 = B1s ∪ {W.w₁} from rfl, Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hw_nB1s), Finset.card_singleton]
  have hS0_ge4 : 4 ≤ S0.card := by omega
  have hm1p : 1 ≤ W.K₁.card := Finset.card_pos.2 ⟨a₁, W.hK₁_a⟩
  have hm2p : 1 ≤ W.K₂.card := Finset.card_pos.2 ⟨a₂, W.hK₂_a⟩
  have hm3p : 1 ≤ W.K₃.card := Finset.card_pos.2 ⟨a₃, W.hK₃_a⟩
  have hsum : d₀ + d₁ + d₂ + d₃ = (if G.edgeFinset.card = 2 * Fintype.card V - 2 then 3 else 2) - (s : ℤ) := by
    dsimp only [d₀, d₁, d₂, d₃, s, s₁, s₂, s₃, F₁, F₂, F₃, S0, B1s, D]
    rcases he with he2 | he1
    · rw [ite_eq_left he2]; omega
    · rw [ite_eq_right (by omega : G.edgeFinset.card ≠ 2 * Fintype.card V - 2)]; omega
  have hsum_le : d₀ + d₁ + d₂ + d₃ ≤ 3 - (s : ℤ) := by split_ifs at hsum <;> omega
  have hF1_c : F₁.card = W.K₁.card + 2 := by
    rw [Finset.card_union_of_disjoint (by simp [show W.u₁ ∉ W.K₁ from fun h => Finset.disjoint_left.1 W.hK₁B₁ h W.hu₁,
      show W.w₁ ∉ W.K₁ from fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁]),
      Finset.card_pair (not_mem_of_eq_mem hw_nB1s (Finset.mem_union_left _ W.hu₁)).symm]
  have hF2_c : F₂.card = W.K₂.card + 2 := by
    rw [Finset.card_union_of_disjoint (by simp [show W.u₂ ∉ W.K₂ from fun h => Finset.disjoint_left.1 W.hK₂B₁ h W.hu₂,
      show W.w₁ ∉ W.K₂ from fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁]),
      Finset.card_pair (not_mem_of_eq_mem hw_nB1s (Finset.mem_union_left _ W.hu₂)).symm]
  have hF3_c : F₃.card = W.K₃.card + 2 := by
    rw [Finset.card_union_of_disjoint (by simp [show W.u₃ ∉ W.K₃ from fun h => Finset.disjoint_left.1 W.hK₃B₁ h W.hu₃,
      show W.w₁ ∉ W.K₃ from fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁]),
      Finset.card_pair (not_mem_of_eq_mem hw_nB1s (Finset.mem_union_left _ W.hu₃)).symm]
  have hS0_lt : S0.card < n := by
    have hB1s_c : B1s.card = (W.B₁ ∪ Finset.univ \ (W.B₁ ∪ {W.w₁} ∪ W.K₁ ∪ W.K₂ ∪ W.K₃ ∪ {z})).card := rfl
    have hK2p : 1 ≤ W.K₂.card := Finset.card_pos.2 ⟨a₂, W.hK₂_a⟩
    have hK3p : 1 ≤ W.K₃.card := Finset.card_pos.2 ⟨a₃, W.hK₃_a⟩
    omega
  -- Immediate `≤ -2` wins via `dense5_of_set`!
  by_cases hd0m2 : d₀ ≤ -2; · exact dense5_of_set (S := S0) ih hS0_lt (by omega) (by dsimp only [d₀] at hd0m2; omega)
  by_cases hd1m2 : d₁ ≤ -2; · exact dense5_of_set (S := F₁) ih (by omega) (by omega) (by dsimp only [d₁] at hd1m2; omega)
  by_cases hd2m2 : d₂ ≤ -2; · exact dense5_of_set (S := F₂) ih (by omega) (by omega) (by dsimp only [d₂] at hd2m2; omega)
  by_cases hd3m2 : d₃ ≤ -2; · exact dense5_of_set (S := F₃) ih (by omega) (by omega) (by dsimp only [d₃] at hd3m2; omega)
  -- Track whether `w₁` has ANY neighbor in `B1s \ {u₁, u₂, u₃}`!
  let Wnb : Finset V := G.neighborFinset W.w₁ ∩ (B1s \ {W.u₁, W.u₂, W.u₃})
  have he_B1s_eq : (edgesIn G B1s).card + s + Wnb.card = (edgesIn G S0).card := by
    have hsplit : edgesIn G S0 = edgesIn G B1s ∪ (G.neighborFinset W.w₁ ∩ B1s).image (fun x => s(x, W.w₁)) := by
      ext e; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
      constructor
      · intro he0; rw [mem_edgesIn] at he0
        induction e using Sym2.ind with | _ x y =>
        have hx := he0.2 x (by simp); have hy := he0.2 y (by simp)
        simp only [S0, Finset.mem_union, Finset.mem_singleton] at hx hy
        rcases hx with hxB | rfl <;> rcases hy with hyB | rfl
        · exact Or.inl ((mem_edgesIn G B1s _).2 ⟨he0.1, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> assumption⟩)
        · exact Or.inr ⟨x, ⟨he0.1.symm, hxB⟩, rfl⟩
        · exact Or.inr ⟨y, ⟨he0.1, hyB⟩, Sym2.eq_swap⟩
        · exact (G.loopless.irrefl _ he0.1).elim
      · rintro (h | ⟨x, ⟨hwx, hxB⟩, rfl⟩)
        · rw [mem_edgesIn] at h ⊢; exact ⟨h.1, fun t ht => Finset.mem_union_left _ (h.2 t ht)⟩
        · exact (mem_edgesIn G S0 _).2 ⟨hwx.symm, fun t ht => by
            rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl
            · exact Finset.mem_union_left _ hxB
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    have hdisj : Disjoint (edgesIn G B1s) ((G.neighborFinset W.w₁ ∩ B1s).image (fun x => s(x, W.w₁))) :=
      Finset.disjoint_left.2 fun e he1 he2 => by
        rcases Finset.mem_image.1 he2 with ⟨x, _, rfl⟩
        exact hw_nB1s ((mem_edgesIn G B1s _).1 he1 |>.2 W.w₁ (by simp))
    have hinj : Set.InjOn (fun x : V => s(x, W.w₁)) (G.neighborFinset W.w₁ ∩ B1s) := fun x _ y _ hxy => by
      rw [Sym2.eq_iff] at hxy; rcases hxy with ⟨h, _⟩ | ⟨h1, h2⟩ <;> [exact h; exact h1.trans h2]
    have hnb_split : (G.neighborFinset W.w₁ ∩ B1s).card = s + Wnb.card := by
      have hu : G.neighborFinset W.w₁ ∩ B1s = (G.neighborFinset W.w₁ ∩ {W.u₁, W.u₂, W.u₃}) ∪ Wnb := by
        ext x; simp only [Wnb, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx1, hx2⟩; by_cases h : x = W.u₁ ∨ x = W.u₂ ∨ x = W.u₃
          · exact Or.inl ⟨hx1, h⟩
          · exact Or.inr ⟨hx1, hx2, h⟩
        · rintro (⟨hx1, rfl | rfl | rfl⟩ | ⟨hx1, hx2, _⟩)
          · exact ⟨hx1, Finset.mem_union_left _ W.hu₁⟩
          · exact ⟨hx1, Finset.mem_union_left _ W.hu₂⟩
          · exact ⟨hx1, Finset.mem_union_left _ W.hu₃⟩
          · exact ⟨hx1, hx2⟩
      have hd : Disjoint (G.neighborFinset W.w₁ ∩ {W.u₁, W.u₂, W.u₃}) Wnb :=
        Finset.disjoint_left.2 fun x hx1 hx2 => (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).2).2 (Finset.mem_inter.1 hx1).2
      have hs_eq : (G.neighborFinset W.w₁ ∩ {W.u₁, W.u₂, W.u₃}).card = s := by
        have h1 : G.neighborFinset W.w₁ ∩ {W.u₁, W.u₂, W.u₃} =
            (if G.Adj W.u₁ W.w₁ then {W.u₁} else ∅) ∪ (if G.Adj W.u₂ W.w₁ then {W.u₂} else ∅) ∪ (if G.Adj W.u₃ W.w₁ then {W.u₃} else ∅) := by
          ext x
          have hadj_iff : ∀ u : V, (G.Adj W.w₁ u ∧ x = u) ↔ (G.Adj u W.w₁ ∧ x = u) :=
            fun u => ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_union]
          constructor
          · rintro ⟨hx, rfl | rfl | rfl⟩
            · exact Or.inl (Or.inl (by simp [hx.symm]))
            · exact Or.inl (Or.inr (by simp [hx.symm]))
            · exact Or.inr (by simp [hx.symm])
          · rintro ((h | h) | h)
            · split_ifs at h with h1a <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at h
              exact ⟨h ▸ h1a.symm, Or.inl h⟩
            · split_ifs at h with h2a <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at h
              exact ⟨h ▸ h2a.symm, Or.inr (Or.inl h)⟩
            · split_ifs at h with h3a <;> simp only [Finset.mem_singleton, Finset.notMem_empty] at h
              exact ⟨h ▸ h3a.symm, Or.inr (Or.inr h)⟩
        have hcard_u : ∀ (u : V), (if G.Adj u W.w₁ then ({u} : Finset V) else ∅).card = if G.Adj u W.w₁ then 1 else 0 :=
          fun u => by split_ifs <;> simp
        rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hcard_u, hcard_u, hcard_u]
        · exact Finset.disjoint_left.2 fun x hx1 hx2 => by split_ifs at hx1 hx2 <;> simp_all
        · exact Finset.disjoint_left.2 fun x hx1 hx2 => by
            simp only [Finset.mem_union] at hx1; rcases hx1 with hx1 | hx1 <;> split_ifs at hx1 hx2 <;> simp_all
      rw [hu, Finset.card_union_of_disjoint hd, hs_eq]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn (by simp), hnb_split]; omega
  have hS0_d0 := @t2_S0_d0 V _ _ G _ n ih hlt z
  have hbranch_d0_t2 := @t2_branch_d0 V _ _ G _ n ih h3 hlt z
  have hgood_w_any := t2_good_w_any h3 hz_n h12 h13 h23 W h31 hB2
  have hbranch_d0_s0_K := @t2_branch_d0_s0_K V _ _ G _ n ih h3 hlt z
  have hbranch_d1_s0_K := @t2_branch_d1_s0_K V _ _ G _ n ih h3 hlt z
  have hB1s_d2_s0 := t2_B1s_d2_s0 ih h3 hlt hz_n h12 h13 h23 W h31 hB2
  -- Reusable set-disjointness & counting helpers matching our Python-verified Type II table!
  have hadd_disj : ∀ {A B : Finset V} {p q : ℕ}, Disjoint A B →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → p + q ≤ (goodSet G).card :=
    fun {A B _ _} hAB hp hq => by
      have hd : Disjoint (goodSet G ∩ A) (goodSet G ∩ B) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hAB (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2
      calc _ + _ ≤ (goodSet G ∩ A).card + (goodSet G ∩ B).card := by omega
        _ = ((goodSet G ∩ A) ∪ (goodSet G ∩ B)).card := (Finset.card_union_of_disjoint hd).symm
        _ ≤ (goodSet G).card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hadd_disj3 : ∀ {A B C : Finset V} {p q r : ℕ}, Disjoint A B → Disjoint A C → Disjoint B C →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → r ≤ (goodSet G ∩ C).card →
      p + q + r ≤ (goodSet G).card :=
    fun {A B C _ _ _} hAB hAC hBC hp hq hr => by
      have hd1 : Disjoint (goodSet G ∩ A) (goodSet G ∩ B) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hAB (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2
      have hd2 : Disjoint ((goodSet G ∩ A) ∪ (goodSet G ∩ B)) (goodSet G ∩ C) :=
        Finset.disjoint_union_left.2
          ⟨Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hAC (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2,
           Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hBC (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩
      have hle : ((goodSet G ∩ A) ∪ (goodSet G ∩ B) ∪ (goodSet G ∩ C)).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left)
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle; omega
  have h4_S0_F : ∀ {Ki : Finset V} {ui : V}, Disjoint B1s Ki → W.w₁ ∉ Ki → ui ∈ B1s →
      4 ≤ (goodSet G ∩ S0).card → 4 ≤ (goodSet G ∩ (Ki ∪ {ui, W.w₁})).card → 5 ≤ (goodSet G).card :=
    fun {Ki ui} hDKi hwKi _ h4S h4F => by
      have hsub : (goodSet G ∩ S0) ∩ (goodSet G ∩ (Ki ∪ {ui, W.w₁})) ⊆ {ui, W.w₁} := fun x hx => by
        have h1 := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2
        have h2 := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
        simp only [S0, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h2 with hK | rfl | rfl
        · rcases h1 with hB | hW
          · exact (Finset.disjoint_left.1 hDKi hB hK).elim
          · exact (hwKi (hW ▸ hK)).elim
        · simp
        · simp
      have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      have hu := Finset.card_union_add_card_inter (goodSet G ∩ S0) (goodSet G ∩ (Ki ∪ {ui, W.w₁}))
      have hleG : ((goodSet G ∩ S0) ∪ (goodSet G ∩ (Ki ∪ {ui, W.w₁}))).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      omega
  have h4_F_F : ∀ {Ki Kj : Finset V} {ui uj : V}, Disjoint Ki Kj → ui ≠ uj →
      ui ∈ B1s → uj ∈ B1s → Disjoint B1s Ki → Disjoint B1s Kj → W.w₁ ∉ Ki → W.w₁ ∉ Kj →
      4 ≤ (goodSet G ∩ (Ki ∪ {ui, W.w₁})).card → 4 ≤ (goodSet G ∩ (Kj ∪ {uj, W.w₁})).card →
      5 ≤ (goodSet G).card :=
    fun {Ki Kj ui uj} hKij huij hui huj hDi hDj hwKi hwKj h4i h4j => by
      have hsub : (goodSet G ∩ (Ki ∪ {ui, W.w₁})) ∩ (goodSet G ∩ (Kj ∪ {uj, W.w₁})) ⊆ {W.w₁} := fun x hx => by
        have h1 := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2
        have h2 := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
        · exact (Finset.disjoint_left.1 hKij h1 h2).elim
        · exact (Finset.disjoint_left.1 hDi (mem_of_eq_mem h2 huj) h1).elim
        · exact (hwKi (mem_of_eq_mem h2.symm h1)).elim
        · exact (Finset.disjoint_left.1 hDj (mem_of_eq_mem h1 hui) h2).elim
        · exact (huij (h1.symm.trans h2)).elim
        · exact (hw_nB1s (mem_of_eq_mem (h2.symm.trans h1) hui)).elim
        · exact (hwKj (mem_of_eq_mem h1.symm h2)).elim
        · exact (hw_nB1s (mem_of_eq_mem (h1.symm.trans h2) huj)).elim
        · exact Finset.mem_singleton.2 h1
      have hle1 : ((goodSet G ∩ (Ki ∪ {ui, W.w₁})) ∩ (goodSet G ∩ (Kj ∪ {uj, W.w₁}))).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hu := Finset.card_union_add_card_inter (goodSet G ∩ (Ki ∪ {ui, W.w₁})) (goodSet G ∩ (Kj ∪ {uj, W.w₁}))
      have hleG : ((goodSet G ∩ (Ki ∪ {ui, W.w₁})) ∪ (goodSet G ∩ (Kj ∪ {uj, W.w₁}))).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      omega
  have h4_B1s_F : ∀ {Ki : Finset V} {ui : V}, Disjoint B1s Ki →
      4 ≤ (goodSet G ∩ B1s).card → 4 ≤ (goodSet G ∩ (Ki ∪ {ui, W.w₁})).card → 5 ≤ (goodSet G).card :=
    fun {Ki ui} hDKi h4B h4F => by
      have hsub : (goodSet G ∩ B1s) ∩ (goodSet G ∩ (Ki ∪ {ui, W.w₁})) ⊆ {ui} := fun x hx => by
        have h1 := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2
        have h2 := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with hK | h | h
        · exact (Finset.disjoint_left.1 hDKi h1 hK).elim
        · exact Finset.mem_singleton.2 h
        · exact (hw_nB1s (mem_of_eq_mem h.symm h1)).elim
      have hle1 : ((goodSet G ∩ B1s) ∩ (goodSet G ∩ (Ki ∪ {ui, W.w₁}))).card ≤ 1 :=
        (Finset.card_le_card hsub).trans (by simp)
      have hu := Finset.card_union_add_card_inter (goodSet G ∩ B1s) (goodSet G ∩ (Ki ∪ {ui, W.w₁}))
      have hleG : ((goodSet G ∩ B1s) ∪ (goodSet G ∩ (Ki ∪ {ui, W.w₁}))).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      omega
  have h4_F_K : ∀ {Ki Kj : Finset V} {ui : V}, Disjoint Ki Kj → ui ∈ B1s → Disjoint B1s Kj → W.w₁ ∉ Kj →
      4 ≤ (goodSet G ∩ (Ki ∪ {ui, W.w₁})).card → 1 ≤ (goodSet G ∩ Kj).card → 5 ≤ (goodSet G).card :=
    fun {Ki Kj ui} hKij hui hDKj hwKj h4i h1j => by
      have := hadd_disj (Finset.disjoint_union_left.2 ⟨hKij, by simp [show ui ∉ Kj from fun h => Finset.disjoint_left.1 hDKj hui h, hwKj]⟩) h4i h1j; omega
  -- Clean exact facts for `d₀ = -1`, `dᵢ = -1`, `dᵢ = 0`, `dᵢ = 1`, `w₁` good!
  have h4_S0 : d₀ = -1 → 4 ≤ (goodSet G ∩ S0).card := fun h =>
    four_good_of_set ih (by omega) hS0_ge4 (by dsimp only [d₀] at h; omega)
  have h4_F1 : d₁ = -1 → 4 ≤ (goodSet G ∩ F₁).card := fun h =>
    four_good_of_dense_branch (G := G) ih.1 (not_mem_of_eq_mem hw_nB1s (Finset.mem_union_left _ W.hu₁)).symm
      (fun hm => Finset.disjoint_left.1 W.hK₁B₁ hm W.hu₁) (fun hm => Finset.disjoint_left.1 W.hK₁B₂ hm W.hw₁)
      (by omega) (by dsimp only [d₁, F₁] at h; omega)
  have h4_F2 : d₂ = -1 → 4 ≤ (goodSet G ∩ F₂).card := fun h =>
    four_good_of_dense_branch (G := G) ih.1 (not_mem_of_eq_mem hw_nB1s (Finset.mem_union_left _ W.hu₂)).symm
      (fun hm => Finset.disjoint_left.1 W.hK₂B₁ hm W.hu₂) (fun hm => Finset.disjoint_left.1 W.hK₂B₂ hm W.hw₁)
      (by omega) (by dsimp only [d₂, F₂] at h; omega)
  have h4_F3 : d₃ = -1 → 4 ≤ (goodSet G ∩ F₃).card := fun h =>
    four_good_of_dense_branch (G := G) ih.1 (not_mem_of_eq_mem hw_nB1s (Finset.mem_union_left _ W.hu₃)).symm
      (fun hm => Finset.disjoint_left.1 W.hK₃B₁ hm W.hu₃) (fun hm => Finset.disjoint_left.1 W.hK₃B₂ hm W.hw₁)
      (by omega) (by dsimp only [d₃, F₃] at h; omega)
  have hzn2 : G.neighborFinset z = {a₂, a₃, a₁} := hz_n.trans (finset_triple_rot _ _ _)
  have hzn3 : G.neighborFinset z = {a₃, a₁, a₂} := hz_n.trans ((finset_triple_rot _ _ _).trans (finset_triple_rot _ _ _))
  have hF2_eq : W.rot.K₁ ∪ {W.rot.u₁, W.rot.w₁} = F₂ := by simp [WMDecompG.rot, F₂, hw12]
  have hF3_eq : W.rot.rot.K₁ ∪ {W.rot.rot.u₁, W.rot.rot.w₁} = F₃ := by simp [WMDecompG.rot, F₃, hw12, hw23]
  have hq0_1 : d₁ = 0 → 4 ≤ (goodSet G ∩ F₁).card ∨ 1 ≤ (goodSet G ∩ W.K₁).card := fun h =>
    hbranch_d0_t2 W hz_n h12 h13 h23 h31 hB2 (by dsimp only [d₁, F₁] at h; omega)
  have hq0_2 : d₂ = 0 → 4 ≤ (goodSet G ∩ F₂).card ∨ 1 ≤ (goodSet G ∩ W.K₂).card := fun h => by
    have hr := hbranch_d0_t2 W.rot hzn2 h23 h12.symm h13.symm h31 hB2
      (by rw [hF2_eq]; dsimp only [WMDecompG.rot, d₂, F₂] at h ⊢; omega)
    rwa [hF2_eq] at hr
  have hq0_3 : d₃ = 0 → 4 ≤ (goodSet G ∩ F₃).card ∨ 1 ≤ (goodSet G ∩ W.K₃).card := fun h => by
    have hr := hbranch_d0_t2 W.rot.rot hzn3 h13.symm h23.symm h12 h31 hB2
      (by rw [hF3_eq]; dsimp only [WMDecompG.rot, d₃, F₃] at h ⊢; omega)
    rwa [hF3_eq] at hr
  have hq0s_1 : d₁ = 0 → ¬ G.Adj W.u₁ W.w₁ → 2 ≤ (goodSet G ∩ W.K₁).card := fun h hns =>
    hbranch_d0_s0_K W hz_n h12 h13 h23 h31 hB2 hns (by dsimp only [d₁, F₁] at h; omega)
  have hq0s_2 : d₂ = 0 → ¬ G.Adj W.u₂ W.w₁ → 2 ≤ (goodSet G ∩ W.K₂).card := fun h hns =>
    hbranch_d0_s0_K W.rot hzn2 h23 h12.symm h13.symm h31 hB2 (by show ¬ G.Adj W.u₂ W.w₂; rwa [← hw12])
      (by rw [hF2_eq]; dsimp only [WMDecompG.rot, d₂, F₂] at h ⊢; omega)
  have hq0s_3 : d₃ = 0 → ¬ G.Adj W.u₃ W.w₁ → 2 ≤ (goodSet G ∩ W.K₃).card := fun h hns =>
    hbranch_d0_s0_K W.rot.rot hzn3 h13.symm h23.symm h12 h31 hB2 (by show ¬ G.Adj W.u₃ W.w₃; rwa [← hw23, ← hw12])
      (by rw [hF3_eq]; dsimp only [WMDecompG.rot, d₃, F₃] at h ⊢; omega)
  have hq1s_1 : d₁ = 1 → ¬ G.Adj W.u₁ W.w₁ → (∃ x ∈ B1s, G.Adj W.w₁ x) → 1 ≤ (goodSet G ∩ W.K₁).card := fun h hns hx =>
    hbranch_d1_s0_K W hz_n h12 h13 h23 h31 hB2 hns (by dsimp only [d₁, F₁] at h; omega) hx
  have hq1s_2 : d₂ = 1 → ¬ G.Adj W.u₂ W.w₁ → (∃ x ∈ B1s, G.Adj W.w₁ x) → 1 ≤ (goodSet G ∩ W.K₂).card := fun h hns ⟨x, hxB, hwx⟩ =>
    have heq : W.rot.B₁ ∪ Finset.univ \ (W.rot.B₁ ∪ {W.rot.w₁} ∪ W.rot.K₁ ∪ W.rot.K₂ ∪ W.rot.K₃ ∪ {z}) = B1s := by
      have hK : W.K₂ ∪ W.K₃ ∪ W.K₁ = W.K₁ ∪ W.K₂ ∪ W.K₃ := by
        rw [Finset.union_assoc W.K₂ W.K₃ W.K₁, Finset.union_comm W.K₂ (W.K₃ ∪ W.K₁),
          Finset.union_assoc W.K₃ W.K₁ W.K₂, Finset.union_comm W.K₃ (W.K₁ ∪ W.K₂)]
      show W.B₁ ∪ Finset.univ \ (W.B₁ ∪ {W.w₂} ∪ W.K₂ ∪ W.K₃ ∪ W.K₁ ∪ {z}) = B1s
      rw [← hw12, Finset.union_assoc (W.B₁ ∪ {W.w₁}) W.K₂ W.K₃,
        Finset.union_assoc (W.B₁ ∪ {W.w₁}) (W.K₂ ∪ W.K₃) W.K₁, hK,
        ← Finset.union_assoc (W.B₁ ∪ {W.w₁}) (W.K₁ ∪ W.K₂) W.K₃,
        ← Finset.union_assoc (W.B₁ ∪ {W.w₁}) W.K₁ W.K₂]
    hbranch_d1_s0_K W.rot hzn2 h23 h12.symm h13.symm h31 hB2 (by show ¬ G.Adj W.u₂ W.w₂; rwa [← hw12])
      (by rw [hF2_eq]; dsimp only [WMDecompG.rot, d₂, F₂] at h ⊢; omega)
      ⟨x, by rwa [heq], by show G.Adj W.w₂ x; rwa [← hw12]⟩
  have hq1s_3 : d₃ = 1 → ¬ G.Adj W.u₃ W.w₁ → (∃ x ∈ B1s, G.Adj W.w₁ x) → 1 ≤ (goodSet G ∩ W.K₃).card := fun h hns ⟨x, hxB, hwx⟩ =>
    have heq : W.rot.rot.B₁ ∪ Finset.univ \ (W.rot.rot.B₁ ∪ {W.rot.rot.w₁} ∪ W.rot.rot.K₁ ∪ W.rot.rot.K₂ ∪ W.rot.rot.K₃ ∪ {z}) = B1s := by
      have hK : W.K₃ ∪ W.K₁ ∪ W.K₂ = W.K₁ ∪ W.K₂ ∪ W.K₃ := by
        rw [Finset.union_assoc W.K₃ W.K₁ W.K₂, Finset.union_comm W.K₃ (W.K₁ ∪ W.K₂)]
      show W.B₁ ∪ Finset.univ \ (W.B₁ ∪ {W.w₃} ∪ W.K₃ ∪ W.K₁ ∪ W.K₂ ∪ {z}) = B1s
      rw [← hw23, ← hw12, Finset.union_assoc (W.B₁ ∪ {W.w₁}) W.K₃ W.K₁,
        Finset.union_assoc (W.B₁ ∪ {W.w₁}) (W.K₃ ∪ W.K₁) W.K₂, hK,
        ← Finset.union_assoc (W.B₁ ∪ {W.w₁}) (W.K₁ ∪ W.K₂) W.K₃,
        ← Finset.union_assoc (W.B₁ ∪ {W.w₁}) W.K₁ W.K₂]
    hbranch_d1_s0_K W.rot.rot hzn3 h13.symm h23.symm h12 h31 hB2 (by show ¬ G.Adj W.u₃ W.w₃; rwa [← hw23, ← hw12])
      (by rw [hF3_eq]; dsimp only [WMDecompG.rot, d₃, F₃] at h ⊢; omega)
      ⟨x, by rwa [heq], by show G.Adj W.w₃ x; rwa [← hw23, ← hw12]⟩
  have hS0_has_nb : (s ≥ 1 ∨ Wnb.Nonempty) → ∃ x ∈ B1s, G.Adj W.w₁ x := fun h => by
    rcases h with hs1 | ⟨x, hx⟩
    · by_cases h1 : G.Adj W.u₁ W.w₁; · exact ⟨W.u₁, Finset.mem_union_left _ W.hu₁, h1.symm⟩
      by_cases h2 : G.Adj W.u₂ W.w₁; · exact ⟨W.u₂, Finset.mem_union_left _ W.hu₂, h2.symm⟩
      by_cases h3a : G.Adj W.u₃ W.w₁; · exact ⟨W.u₃, Finset.mem_union_left _ W.hu₃, h3a.symm⟩
      simp [s, s₁, s₂, s₃, h1, h2, h3a] at hs1
    · exact ⟨x, (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx).2).1, (SimpleGraph.mem_neighborFinset G W.w₁ x).1 (Finset.mem_inter.1 hx).1⟩
  have hno_nb_eq : ¬ (s ≥ 1 ∨ Wnb.Nonempty) → s = 0 ∧ Wnb = ∅ := fun h => by
    push Not at h; exact ⟨by omega, h.2⟩
  -- Helper: `5 ≤ |goodSet G|` from `d₀ = 0, ¬ G.Adj u_r w₁` -> `2 ≤ |goodSet G ∩ B1s.erase u_r|`!
  have h2_B1s_erase : d₀ = 0 → ∀ {c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃),
      G.neighborFinset z = {c₁, c₂, c₃} → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
      3 ≤ R.B₁.card → R.B₂.card = 1 → ¬ G.Adj R.u₁ R.w₁ →
      (R.B₁ ∪ (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z})) = B1s) →
      R.w₁ = W.w₁ →
      2 ≤ (goodSet G ∩ B1s.erase R.u₁).card := by
    intro hd0z c₁ c₂ c₃ R hzn h12' h13' h23' h31' hB2' hns hBeq hwR
    have hres := hS0_d0 R hzn h12' h13' h23' h31' hB2' hns (by
      have hS0e : (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z})) ∪ R.B₁ ∪ {R.w₁} = S0 := by
        rw [Finset.union_comm _ R.B₁, hBeq, hwR]
      rw [hS0e, hBeq]; dsimp only [d₀] at hd0z; omega)
    rwa [hBeq] at hres
  have h5_w_K_sum : (∃ x ∈ B1s, G.Adj W.w₁ x) → ∀ {A B C : Finset V} {p q r : ℕ},
      Disjoint A B → Disjoint A C → Disjoint B C → W.w₁ ∉ A → W.w₁ ∉ B → W.w₁ ∉ C →
      p ≤ (goodSet G ∩ A).card → q ≤ (goodSet G ∩ B).card → r ≤ (goodSet G ∩ C).card →
      4 ≤ p + q + r → 5 ≤ (goodSet G).card :=
    fun hnb {A B C p q r} hAB hAC hBC hwA hwB hwC hp hq hr h4 => by
      have hgw := (mem_goodSet G W.w₁).2 (hgood_w_any hnb)
      have h1w : 1 ≤ (goodSet G ∩ {W.w₁}).card := by simp [hgw]
      have hd1 : Disjoint (goodSet G ∩ A) (goodSet G ∩ B) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hAB (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2
      have hd2 : Disjoint ((goodSet G ∩ A) ∪ (goodSet G ∩ B)) (goodSet G ∩ C) :=
        Finset.disjoint_union_left.2
          ⟨Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hAC (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2,
           Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hBC (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩
      have hd3 : Disjoint ((goodSet G ∩ A) ∪ (goodSet G ∩ B) ∪ (goodSet G ∩ C)) (goodSet G ∩ {W.w₁}) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => by
          have hw := Finset.mem_singleton.1 (Finset.mem_inter.1 hx2).2
          subst hw
          simp only [Finset.mem_union, Finset.mem_inter] at hx1
          rcases hx1 with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> [exact hwA h; exact hwB h; exact hwC h]
      have hle : ((goodSet G ∩ A) ∪ (goodSet G ∩ B) ∪ (goodSet G ∩ C) ∪ (goodSet G ∩ {W.w₁})).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset
          Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left) Finset.inter_subset_left)
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle
      omega
  have hwK1 : W.w₁ ∉ W.K₁ := fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁
  have hwK2 : W.w₁ ∉ W.K₂ := fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁
  have hwK3 : W.w₁ ∉ W.K₃ := fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁
  have hB1s_4_of_dense : 2 * B1s.card - 2 ≤ (edgesIn G B1s).card → 4 ≤ B1s.card := fun hde => by
    by_contra hlt4; have hc : B1s.card = 3 := by omega
    have hb := card_edgesIn_le_choose2 G B1s; rw [hc] at hb hde; omega
  -- Clean exact `d₀ = -1` case!
  by_cases hd0n : d₀ = -1
  · have h4S := h4_S0 hd0n
    by_cases h1le : d₁ ≤ 0
    · rcases (if h0 : d₁ = 0 then hq0_1 h0 else Or.inl (h4_F1 (by omega))) with h41 | h11
      · exact h4_S0_F hDK₁ hwK1 (Finset.mem_union_left _ W.hu₁) h4S h41
      · have := hadd_disj (Finset.disjoint_union_left.2 ⟨hDK₁, by simp [hwK1]⟩) h4S h11; omega
    by_cases h2le : d₂ ≤ 0
    · rcases (if h0 : d₂ = 0 then hq0_2 h0 else Or.inl (h4_F2 (by omega))) with h42 | h12'
      · exact h4_S0_F hDK₂ hwK2 (Finset.mem_union_left _ W.hu₂) h4S h42
      · have := hadd_disj (Finset.disjoint_union_left.2 ⟨hDK₂, by simp [hwK2]⟩) h4S h12'; omega
    by_cases h3le : d₃ ≤ 0
    · rcases (if h0 : d₃ = 0 then hq0_3 h0 else Or.inl (h4_F3 (by omega))) with h43 | h13'
      · exact h4_S0_F hDK₃ hwK3 (Finset.mem_union_left _ W.hu₃) h4S h43
      · have := hadd_disj (Finset.disjoint_union_left.2 ⟨hDK₃, by simp [hwK3]⟩) h4S h13'; omega
    by_cases hnb : s ≥ 1 ∨ Wnb.Nonempty
    · have hex := hS0_has_nb hnb
      by_cases h1o : d₁ = 1 ∧ ¬ G.Adj W.u₁ W.w₁
      · have := hadd_disj (Finset.disjoint_union_left.2 ⟨hDK₁, by simp [hwK1]⟩) h4S (hq1s_1 h1o.1 h1o.2 hex); omega
      by_cases h2o : d₂ = 1 ∧ ¬ G.Adj W.u₂ W.w₁
      · have := hadd_disj (Finset.disjoint_union_left.2 ⟨hDK₂, by simp [hwK2]⟩) h4S (hq1s_2 h2o.1 h2o.2 hex); omega
      by_cases h3o : d₃ = 1 ∧ ¬ G.Adj W.u₃ W.w₁
      · have := hadd_disj (Finset.disjoint_union_left.2 ⟨hDK₃, by simp [hwK3]⟩) h4S (hq1s_3 h3o.1 h3o.2 hex); omega
      by_cases ha1 : G.Adj W.u₁ W.w₁ <;> by_cases ha2 : G.Adj W.u₂ W.w₁ <;> by_cases ha3 : G.Adj W.u₃ W.w₁ <;> (simp only [s, s₁, s₂, s₃, ha1, ha2, ha3, ite_true, ite_false] at hsum_le; simp only [ha1, ha2, ha3, not_true_eq_false, not_false_eq_true, and_false, and_true] at h1o h2o h3o; omega)
    · obtain ⟨hs0, hWnb0⟩ := hno_nb_eq hnb
      have : Wnb.card = 0 := by simp [hWnb0]
      exact dense5_of_set (S := B1s) ih (by omega) (by omega) (by dsimp only [d₀] at hd0n; omega)
  -- Clean exact `some dᵢ = -1` case!
  have hd01_4 : d₀ = 1 → s = 0 → Wnb = ∅ → 4 ≤ (goodSet G ∩ B1s).card := fun hd01 hs0 hWnb0 => by
    have hWc : Wnb.card = 0 := by simp [hWnb0]
    exact four_good_of_set (S := B1s) ih (by omega) (hB1s_4_of_dense (by dsimp only [d₀] at hd01; omega)) (by dsimp only [d₀] at hd01; omega)
  have hS0e1 : d₀ = 0 → ¬ G.Adj W.u₁ W.w₁ → 2 ≤ (goodSet G ∩ B1s.erase W.u₁).card := fun h hns =>
    h2_B1s_erase h W hz_n h12 h13 h23 h31 hB2 hns rfl rfl
  have hBeq2 : W.rot.B₁ ∪ Finset.univ \ (W.rot.B₁ ∪ {W.rot.w₁} ∪ W.rot.K₁ ∪ W.rot.K₂ ∪ W.rot.K₃ ∪ {z}) = B1s := by
    have hK : W.K₂ ∪ W.K₃ ∪ W.K₁ = W.K₁ ∪ W.K₂ ∪ W.K₃ := by
      rw [Finset.union_assoc W.K₂ W.K₃ W.K₁, Finset.union_comm W.K₂ (W.K₃ ∪ W.K₁),
        Finset.union_assoc W.K₃ W.K₁ W.K₂, Finset.union_comm W.K₃ (W.K₁ ∪ W.K₂)]
    show W.B₁ ∪ Finset.univ \ (W.B₁ ∪ {W.w₂} ∪ W.K₂ ∪ W.K₃ ∪ W.K₁ ∪ {z}) = B1s
    rw [← hw12, Finset.union_assoc (W.B₁ ∪ {W.w₁}) W.K₂ W.K₃,
      Finset.union_assoc (W.B₁ ∪ {W.w₁}) (W.K₂ ∪ W.K₃) W.K₁, hK,
      ← Finset.union_assoc (W.B₁ ∪ {W.w₁}) (W.K₁ ∪ W.K₂) W.K₃,
      ← Finset.union_assoc (W.B₁ ∪ {W.w₁}) W.K₁ W.K₂]
  have hBeq3 : W.rot.rot.B₁ ∪ Finset.univ \ (W.rot.rot.B₁ ∪ {W.rot.rot.w₁} ∪ W.rot.rot.K₁ ∪ W.rot.rot.K₂ ∪ W.rot.rot.K₃ ∪ {z}) = B1s := by
    have hK : W.K₃ ∪ W.K₁ ∪ W.K₂ = W.K₁ ∪ W.K₂ ∪ W.K₃ := by
      rw [Finset.union_assoc W.K₃ W.K₁ W.K₂, Finset.union_comm W.K₃ (W.K₁ ∪ W.K₂)]
    show W.B₁ ∪ Finset.univ \ (W.B₁ ∪ {W.w₃} ∪ W.K₃ ∪ W.K₁ ∪ W.K₂ ∪ {z}) = B1s
    rw [← hw23, ← hw12, Finset.union_assoc (W.B₁ ∪ {W.w₁}) W.K₃ W.K₁,
      Finset.union_assoc (W.B₁ ∪ {W.w₁}) (W.K₃ ∪ W.K₁) W.K₂, hK,
      ← Finset.union_assoc (W.B₁ ∪ {W.w₁}) (W.K₁ ∪ W.K₂) W.K₃,
      ← Finset.union_assoc (W.B₁ ∪ {W.w₁}) W.K₁ W.K₂]
  have hS0e2 : d₀ = 0 → ¬ G.Adj W.u₂ W.w₁ → 2 ≤ (goodSet G ∩ B1s.erase W.u₂).card := fun h hns =>
    h2_B1s_erase h W.rot hzn2 h23 h12.symm h13.symm h31 hB2 (by show ¬ G.Adj W.u₂ W.w₂; rwa [← hw12]) hBeq2 hw12.symm
  have hS0e3 : d₀ = 0 → ¬ G.Adj W.u₃ W.w₁ → 2 ≤ (goodSet G ∩ B1s.erase W.u₃).card := fun h hns =>
    h2_B1s_erase h W.rot.rot hzn3 h13.symm h23.symm h12 h31 hB2 (by show ¬ G.Adj W.u₃ W.w₃; rwa [← hw23, ← hw12]) hBeq3 (hw12.trans hw23).symm
  have hs_1 : G.Adj W.u₁ W.w₁ → 1 ≤ s := fun h => by dsimp only [s, s₁]; rw [ite_eq_left h]; omega
  have hs_2 : G.Adj W.u₂ W.w₁ → 1 ≤ s := fun h => by dsimp only [s, s₂]; rw [ite_eq_left h]; omega
  have hs_3 : G.Adj W.u₃ W.w₁ → 1 ≤ s := fun h => by dsimp only [s, s₃]; rw [ite_eq_left h]; omega
  have hs3_all : G.Adj W.u₁ W.w₁ → G.Adj W.u₂ W.w₁ → G.Adj W.u₃ W.w₁ → s = 3 := fun h1 h2 h3a => by
    simp [s, s₁, s₂, s₃, h1, h2, h3a]
  by_cases hd1n : d₁ = -1
  · exact t2_di_neg hd1n (by omega) (by omega) (by omega) hw_nB1s W.hK12 W.hK13 hDK₁ hDK₂ hDK₃ hu12 hu13
      (Finset.mem_union_left _ W.hu₁) (Finset.mem_union_left _ W.hu₂) (Finset.mem_union_left _ W.hu₃)
      hwK1 hwK2 hwK3 (h4_F1 hd1n) h4_F_F h4_F_K h4_B1s_F hS0_has_nb hno_nb_eq hd01_4
      h4_F2 h4_F3 hq0_2 hq0_3 hq1s_2 hq1s_3 hS0e2 hS0e3 hS0e1
      (fun h1 h2 h3' => hB1s_d2_s0 h1 h2 h3' W.u₁ (by simp)) hsum_le hs_2 hs_3 hs3_all
      (fun h2 h3a => by dsimp only [s, s₂, s₃]; rw [ite_eq_left h2, ite_eq_left h3a]; omega)
  by_cases hd2n : d₂ = -1
  · exact t2_di_neg hd2n (by omega) (by omega) (by omega) hw_nB1s W.hK23 W.hK12.symm hDK₂ hDK₃ hDK₁ hu23 hu12.symm
      (Finset.mem_union_left _ W.hu₂) (Finset.mem_union_left _ W.hu₃) (Finset.mem_union_left _ W.hu₁)
      hwK2 hwK3 hwK1 (h4_F2 hd2n) h4_F_F h4_F_K h4_B1s_F hS0_has_nb hno_nb_eq hd01_4
      h4_F3 h4_F1 hq0_3 hq0_1 hq1s_3 hq1s_1 hS0e3 hS0e1 hS0e2
      (fun h1 h2 h3' => hB1s_d2_s0 h1 h2 h3' W.u₂ (by simp)) (by linarith) hs_3 hs_1
      (fun h2 h3a h1 => hs3_all h1 h2 h3a)
      (fun h3a h1 => by dsimp only [s, s₁, s₃]; rw [ite_eq_left h1, ite_eq_left h3a]; omega)
  by_cases hd3n : d₃ = -1
  · exact t2_di_neg hd3n (by omega) (by omega) (by omega) hw_nB1s W.hK13.symm W.hK23.symm hDK₃ hDK₁ hDK₂ hu13.symm hu23.symm
      (Finset.mem_union_left _ W.hu₃) (Finset.mem_union_left _ W.hu₁) (Finset.mem_union_left _ W.hu₂)
      hwK3 hwK1 hwK2 (h4_F3 hd3n) h4_F_F h4_F_K h4_B1s_F hS0_has_nb hno_nb_eq hd01_4
      h4_F1 h4_F2 hq0_1 hq0_2 hq1s_1 hq1s_2 hS0e1 hS0e2 hS0e3
      (fun h1 h2 h3' => hB1s_d2_s0 h1 h2 h3' W.u₃ (by simp)) (by linarith) hs_1 hs_2
      (fun h3a h1 h2 => hs3_all h1 h2 h3a)
      (fun h1 h2 => by dsimp only [s, s₁, s₂]; rw [ite_eq_left h1, ite_eq_left h2]; omega)
  -- Now ALL FOUR deficits `d₀, d₁, d₂, d₃ ≥ 0`!
  have hd0_0_s0 : d₀ = 0 → s = 0 → Wnb = ∅ → 5 ≤ (goodSet G).card := fun hd0z hs0 hWnb0 => by
    have hWc : Wnb.card = 0 := by simp [hWnb0]
    exact dense5_of_set (S := B1s) ih (by omega) (by omega) (by dsimp only [d₀] at hd0z; omega)
  -- Clean exact `s = 3`, `d₀ = 0`, `d₀ = 1`, `d₀ = 2`, `d₀ = 3` dispatch!
  have h1_all : ∀ {Ki Kj Kk : Finset V} {ui uj uk : V},
      Disjoint Ki Kj → Disjoint Ki Kk → Disjoint Kj Kk →
      ui ≠ uj → ui ≠ uk → uj ≠ uk → ui ∈ B1s → uj ∈ B1s → uk ∈ B1s →
      Disjoint B1s Ki → Disjoint B1s Kj → Disjoint B1s Kk →
      W.w₁ ∉ Ki → W.w₁ ∉ Kj → W.w₁ ∉ Kk →
      (4 ≤ (goodSet G ∩ (Ki ∪ {ui, W.w₁})).card ∨ 1 ≤ (goodSet G ∩ Ki).card) →
      (4 ≤ (goodSet G ∩ (Kj ∪ {uj, W.w₁})).card ∨ 1 ≤ (goodSet G ∩ Kj).card) →
      (4 ≤ (goodSet G ∩ (Kk ∪ {uk, W.w₁})).card ∨ 1 ≤ (goodSet G ∩ Kk).card) →
      (∃ x ∈ B1s, G.Adj W.w₁ x) →
      (2 ≤ (goodSet G ∩ Ki).card ∨ 2 ≤ (goodSet G ∩ Kj).card ∨ 2 ≤ (goodSet G ∩ Kk).card ∨
       ∃ u, 2 ≤ (goodSet G ∩ B1s.erase u).card) →
      5 ≤ (goodSet G).card := by
    intro Ki Kj Kk ui uj uk hKij hKik hKjk huij huik hujk hui huj huk hDi hDj hDk hwKi hwKj hwKk h1 h2 h3' hex hbonus
    rcases h1 with h41 | h11
    · rcases h2 with h42 | h12'
      · exact h4_F_F hKij huij hui huj hDi hDj hwKi hwKj h41 h42
      · exact h4_F_K hKij hui hDj hwKj h41 h12'
    rcases h2 with h42 | h12'
    · exact h4_F_K hKij.symm huj hDi hwKi h42 h11
    rcases h3' with h43 | h13'
    · exact h4_F_K hKik.symm huk hDi hwKi h43 h11
    rcases hbonus with h2i | h2j | h2k | ⟨u, h2B⟩
    · exact h5_w_K_sum hex hKij hKik hKjk hwKi hwKj hwKk h2i h12' h13' (by omega)
    · exact h5_w_K_sum hex hKij hKik hKjk hwKi hwKj hwKk h11 h2j h13' (by omega)
    · exact h5_w_K_sum hex hKij hKik hKjk hwKi hwKj hwKk h11 h12' h2k (by omega)
    · have hd1 : Disjoint (goodSet G ∩ B1s.erase u) (goodSet G ∩ Ki) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hDi (Finset.mem_of_mem_erase (Finset.mem_inter.1 hx1).2) (Finset.mem_inter.1 hx2).2
      have hd2 : Disjoint ((goodSet G ∩ B1s.erase u) ∪ (goodSet G ∩ Ki)) (goodSet G ∩ Kj) :=
        Finset.disjoint_union_left.2
          ⟨Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hDj (Finset.mem_of_mem_erase (Finset.mem_inter.1 hx1).2) (Finset.mem_inter.1 hx2).2,
           Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hKij (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩
      have hd3 : Disjoint ((goodSet G ∩ B1s.erase u) ∪ (goodSet G ∩ Ki) ∪ (goodSet G ∩ Kj)) (goodSet G ∩ Kk) :=
        Finset.disjoint_union_left.2
          ⟨Finset.disjoint_union_left.2
            ⟨Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hDk (Finset.mem_of_mem_erase (Finset.mem_inter.1 hx1).2) (Finset.mem_inter.1 hx2).2,
             Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hKik (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩,
           Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hKjk (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩
      have hle : ((goodSet G ∩ B1s.erase u) ∪ (goodSet G ∩ Ki) ∪ (goodSet G ∩ Kj) ∪ (goodSet G ∩ Kk)).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset
          Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left) Finset.inter_subset_left)
      rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle
      omega
  -- Now dispatch `s = 3` vs `d₀ = 0, 1, 2, 3`!
  by_cases hs3 : s = 3
  · -- `d₀ = d₁ = d₂ = d₃ = 0`, `e = 2n - 2`, `e(S0) = 2|B1s| - 1 = 2|S0| - 3`!
    have hd0z : d₀ = 0 := by omega
    have hd1z : d₁ = 0 := by omega
    have hd2z : d₂ = 0 := by omega
    have hd3z : d₃ = 0 := by omega
    have hnb : ∃ x ∈ B1s, G.Adj W.w₁ x := hS0_has_nb (Or.inl (by omega))
    -- For `S0`: either `{u₁, u₂, u₃}` is `K₃` (then `u₁, u₂, u₃` are ALL good → `3` in `B1s` + `K₁(1) + K₂(1) = 5`!)
    -- OR some pair `uᵢ, uⱼ` is non-adjacent → `addEdge G[S0] uᵢ uⱼ` gives `2` in `S0 \ {uᵢ, uⱼ}` (disjoint from `K₁, K₂, K₃`!) → `2 + 1 + 1 + 1 = 5`!
    have hS0_2 : 2 ≤ (goodSet G ∩ S0).card := by
      have hpair_na : ∀ {c₁ c₂ c₃ : V} (R : WMDecompG G z c₁ c₂ c₃),
          G.neighborFinset z = {c₁, c₂, c₃} → c₁ ≠ c₂ → c₁ ≠ c₃ → c₂ ≠ c₃ →
          3 ≤ R.B₁.card → R.B₂.card = 1 → ¬ G.Adj R.u₁ R.u₂ →
          (R.B₁ ∪ (Finset.univ \ (R.B₁ ∪ {R.w₁} ∪ R.K₁ ∪ R.K₂ ∪ R.K₃ ∪ {z})) = B1s) →
          R.w₁ = W.w₁ →
          2 ≤ (goodSet G ∩ S0).card := by
        intro c₁ c₂ c₃ R hzn h12' h13' h23' h31' hB2' hna hBeq hwR
        have hcz1 : G.Adj c₁ z := ((SimpleGraph.mem_neighborFinset G z c₁).1 (hzn.symm ▸ by simp)).symm
        have hcz2 : G.Adj c₂ z := ((SimpleGraph.mem_neighborFinset G z c₂).1 (hzn.symm ▸ by simp)).symm
        obtain ⟨q1u, hq1up, hq1ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₁B₂ h R.hw₁) R.hK₁_a R.hp₁_path R.ha₁_p₁ R.hp₁_in
        obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₂) R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
        have ⟨_, _, _, hu12', _, _, _, _, hz_nB1s', hDK₁', hDK₂', _, _, _, _⟩ := branch_edge_count_type2 R hzn h12' h13' h23' h31' hB2'
        let mid : G.Walk c₁ R.u₂ := .cons hcz1 (.cons hcz2.symm q2u.reverse)
        have hmid_p : mid.IsPath := by
          rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, by rw [Walk.support_reverse]; exact List.nodup_reverse.2 hq2up.support_nodup⟩
          · simp only [List.mem_cons, Walk.support_reverse, List.mem_reverse, not_or]
            exact ⟨G.ne_of_adj hcz1, fun hm => by
              rcases hq2ui c₁ hm with h | h <;> [exact Finset.disjoint_left.1 R.hK₁B₁ R.hK₁_a (mem_of_eq_mem h R.hu₂); exact Finset.disjoint_left.1 R.hK12 R.hK₁_a h]⟩
          · rw [Walk.support_reverse, List.mem_reverse]; intro hm
            rcases hq2ui z hm with h | h <;> [exact R.hzB₁ (mem_of_eq_mem h R.hu₂); exact R.hzK₂ h]
        let r : G.Walk R.u₁ R.u₂ := q1u.append mid
        have hrp : r.IsPath := isPath_append_of_inter hq1up hmid_p fun x hx1 hx2 => by
          simp only [mid, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx2
          rcases hq1ui x hx1 with hxu1 | hK1 <;> rcases hx2 with hxd1 | hxz | h2'
          · exact (Finset.disjoint_left.1 R.hK₁B₁ (mem_of_eq_mem (hxu1.symm.trans hxd1) R.hK₁_a) R.hu₁).elim
          · exact (R.hzB₁ (mem_of_eq_mem (hxz.symm.trans hxu1) R.hu₁)).elim
          · rcases hq2ui x h2' with hxu2 | hK2
            · exact (hu12' (hxu1.symm.trans hxu2)).elim
            · exact (Finset.disjoint_left.1 R.hK₂B₁ hK2 (mem_of_eq_mem hxu1 R.hu₁)).elim
          · exact hxd1
          · exact (R.hzK₁ (mem_of_eq_mem hxz.symm hK1)).elim
          · rcases hq2ui x h2' with hxu2 | hK2
            · exact (Finset.disjoint_left.1 R.hK₁B₁ hK1 (mem_of_eq_mem hxu2 R.hu₂)).elim
            · exact (Finset.disjoint_left.1 R.hK12 hK1 hK2).elim
        have h2 := two_good_in_set_nonadj ih (by omega) hS0_ge4
          (Finset.mem_union_left _ (hBeq ▸ Finset.mem_union_left _ R.hu₁))
          (Finset.mem_union_left _ (hBeq ▸ Finset.mem_union_left _ R.hu₂))
          hu12' hna (by dsimp only [d₀] at hd0z; omega) r hrp fun x hx hxS => by
            rcases (mem_support_append_iff q1u mid x).1 hx with h1 | h2
            · rcases hq1ui x h1 with h | h
              · exact Or.inl h
              · exfalso; rcases Finset.mem_union.1 hxS with hB | hW
                · exact Finset.disjoint_left.1 hDK₁' (hBeq.symm ▸ hB) h
                · exact Finset.disjoint_left.1 R.hK₁B₂ h (mem_of_eq_mem ((Finset.mem_singleton.1 hW).trans hwR.symm) R.hw₁)
            · simp only [mid, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2
              rcases h2 with h | h | h2'
              · exfalso; rcases Finset.mem_union.1 hxS with hB | hW
                · exact Finset.disjoint_left.1 hDK₁' (hBeq.symm ▸ hB) (mem_of_eq_mem h R.hK₁_a)
                · exact Finset.disjoint_left.1 R.hK₁B₂ (mem_of_eq_mem h R.hK₁_a) (mem_of_eq_mem ((Finset.mem_singleton.1 hW).trans hwR.symm) R.hw₁)
              · exfalso; rcases Finset.mem_union.1 hxS with hB | hW
                · exact hz_nB1s' (mem_of_eq_mem h.symm (hBeq.symm ▸ hB))
                · exact R.hzB₂ (mem_of_eq_mem (h.symm.trans ((Finset.mem_singleton.1 hW).trans hwR.symm)) R.hw₁)
              · rcases hq2ui x h2' with h | h
                · exact Or.inr h
                · exfalso; rcases Finset.mem_union.1 hxS with hB | hW
                  · exact Finset.disjoint_left.1 hDK₂' (hBeq.symm ▸ hB) h
                  · exact Finset.disjoint_left.1 R.hK₂B₂ h (mem_of_eq_mem ((Finset.mem_singleton.1 hW).trans hwR.symm) R.hw₁)
        exact h2.trans (Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset))
      by_cases h12e : ¬ G.Adj W.u₁ W.u₂; · exact hpair_na W hz_n h12 h13 h23 h31 hB2 h12e rfl rfl
      by_cases h23e : ¬ G.Adj W.u₂ W.u₃; · exact hpair_na W.rot hzn2 h23 h12.symm h13.symm h31 hB2 h23e hBeq2 hw12.symm
      by_cases h31e : ¬ G.Adj W.u₃ W.u₁; · exact hpair_na W.rot.rot hzn3 h13.symm h23.symm h12 h31 hB2 h31e hBeq3 (hw12.trans hw23).symm
      push Not at h12e h23e h31e
      have hgw := (mem_goodSet G W.w₁).2 (hgood_w_any hnb)
      have hgu1 : IsGoodVertex G W.u₁ := by
        obtain ⟨t₁, ht1K, hu1t1, q₁, hq1p, ht1q, hq1i⟩ := (path_in_branch_hitting_neighbor h3
          (not_mem_of_eq_mem hw_nB1s (Finset.mem_union_left _ W.hu₁)).symm (not_mem_of_eq_mem W.hzB₁ W.hu₁).symm (not_mem_of_eq_mem W.hzB₂ W.hw₁).symm
          (fun h => Finset.disjoint_left.1 W.hK₁B₁ h W.hu₁) (fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁)
          W.hzK₁ W.hK₁_a W.hbound₁ W.hp₁_path W.ha₁_p₁ W.hp₁_in).2
        obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₂) W.hK₂_a W.hp₂_path W.ha₂_p₂ W.hp₂_in
        let p3c : G.Walk W.u₃ W.w₁ := W.p₃.copy rfl (hw12.trans hw23).symm
        exact good_u1_of_K3_branches hu12 hu13 hu23 h12e h31e.symm h23e haz1 haz2 h12
          W.hK₁_a W.hK₂_a ht1K hu1t1 W.hzK₁ W.hzK₂ W.hzK₃ W.hK12 W.hK13 W.hK23
          W.hK₁B₂ W.hK₂B₂ W.hK₃B₂ W.hzB₂
          (fun h => Finset.disjoint_left.1 W.hK₁B₁ h W.hu₁) (fun h => Finset.disjoint_left.1 W.hK₂B₁ h W.hu₁)
          (fun h => Finset.disjoint_left.1 W.hK₃B₁ h W.hu₁) (fun h => Finset.disjoint_left.1 W.hB12 W.hu₁ h) (not_mem_of_eq_mem W.hzB₁ W.hu₁).symm
          (fun h => Finset.disjoint_left.1 W.hK₁B₁ h W.hu₂) (fun h => Finset.disjoint_left.1 W.hK₂B₁ h W.hu₂)
          (fun h => Finset.disjoint_left.1 W.hK₃B₁ h W.hu₂) (fun h => Finset.disjoint_left.1 W.hB12 W.hu₂ h) (not_mem_of_eq_mem W.hzB₁ W.hu₂).symm
          (fun h => Finset.disjoint_left.1 W.hK₁B₁ h W.hu₃) (fun h => Finset.disjoint_left.1 W.hK₂B₁ h W.hu₃)
          (fun h => Finset.disjoint_left.1 W.hK₃B₁ h W.hu₃) (fun h => Finset.disjoint_left.1 W.hB12 W.hu₃ h) (not_mem_of_eq_mem W.hzB₁ W.hu₃).symm
          W.hw₁ W.hw₁ q₁ hq1p ht1q hq1i .nil (by rw [Walk.isPath_def]; simp) (fun x hx => by simp at hx; exact hx ▸ W.hw₁)
          p3c (by rw [Walk.isPath_def, Walk.support_copy]; exact W.hp₃_path.support_nodup)
          (fun x hx => by rw [Walk.support_copy] at hx; rcases W.hp₃_in x hx with h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl ((hw12.trans hw23) ▸ h)); exact Or.inr (Or.inr h)])
          q2u hq2up hq2ui
      have hsub : ({W.u₁, W.w₁} : Finset V) ⊆ goodSet G ∩ S0 := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgu1, Finset.mem_union_left _ (Finset.mem_union_left _ W.hu₁)⟩
        · exact Finset.mem_inter.2 ⟨hgw, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
      exact (Finset.card_pair (not_mem_of_eq_mem hw_nB1s (Finset.mem_union_left _ W.hu₁)).symm).symm.trans_le (Finset.card_le_card hsub)
    -- Combine `S0(2)` with `K₁(1) + K₂(1) + K₃(1)` (or `F_i(4) + K_j(1)` = `5`)!
    rcases hq0_1 hd1z with h41 | h11
    · rcases hq0_2 hd2z with h42 | h12'
      · exact h4_F_F W.hK12 hu12 (Finset.mem_union_left _ W.hu₁) (Finset.mem_union_left _ W.hu₂) hDK₁ hDK₂ hwK1 hwK2 h41 h42
      · exact h4_F_K W.hK12 (Finset.mem_union_left _ W.hu₁) hDK₂ hwK2 h41 h12'
    rcases hq0_2 hd2z with h42 | h12'; · exact h4_F_K W.hK12.symm (Finset.mem_union_left _ W.hu₂) hDK₁ hwK1 h42 h11
    rcases hq0_3 hd3z with h43 | h13'; · exact h4_F_K W.hK13.symm (Finset.mem_union_left _ W.hu₃) hDK₁ hwK1 h43 h11
    have hd1 : Disjoint (goodSet G ∩ S0) (goodSet G ∩ W.K₁) :=
      Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 (Finset.disjoint_union_left.2 ⟨hDK₁, by simp [hwK1]⟩) (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2
    have hd2 : Disjoint ((goodSet G ∩ S0) ∪ (goodSet G ∩ W.K₁)) (goodSet G ∩ W.K₂) :=
      Finset.disjoint_union_left.2
        ⟨Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 (Finset.disjoint_union_left.2 ⟨hDK₂, by simp [hwK2]⟩) (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2,
         Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 W.hK12 (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩
    have hd3 : Disjoint ((goodSet G ∩ S0) ∪ (goodSet G ∩ W.K₁) ∪ (goodSet G ∩ W.K₂)) (goodSet G ∩ W.K₃) :=
      Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2
          ⟨Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 (Finset.disjoint_union_left.2 ⟨hDK₃, by simp [hwK3]⟩) (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2,
           Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 W.hK13 (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩,
         Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 W.hK23 (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩
    have hle : ((goodSet G ∩ S0) ∪ (goodSet G ∩ W.K₁) ∪ (goodSet G ∩ W.K₂) ∪ (goodSet G ∩ W.K₃)).card ≤ (goodSet G).card :=
      Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset
        Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left) Finset.inter_subset_left)
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle
    omega
  -- `s < 3`, all `d₀, d₁, d₂, d₃ ≥ 0`!
  have hs_lt3 : s ≤ 2 := by dsimp only [s, s₁, s₂, s₃] at hs3 ⊢; split_ifs at hs3 ⊢ <;> omega
  exact t2_dispatch (by omega) (by omega) (by omega) (by omega) hsum_le rfl hs_lt3
    W.hK12 W.hK13 W.hK23 hu12 hu13 hu23
    (Finset.mem_union_left _ W.hu₁) (Finset.mem_union_left _ W.hu₂) (Finset.mem_union_left _ W.hu₃)
    hDK₁ hDK₂ hDK₃ hw_nB1s hwK1 hwK2 hwK3
    hS0_has_nb hno_nb_eq hd0_0_s0 hd01_4
    hq0_1 hq0_2 hq0_3 hq0s_1 hq0s_2 hq0s_3 hq1s_1 hq1s_2 hq1s_3
    hS0e1 hS0e2 hS0e3 hB1s_d2_s0
    hadd_disj hadd_disj3 h5_w_K_sum h1_all

end Erdos916Proofs
