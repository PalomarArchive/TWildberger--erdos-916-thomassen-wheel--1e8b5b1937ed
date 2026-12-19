/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos916Proofs.Connectivity

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Watkins–Mesner (1967) Three-Vertex Cycle Obstruction Theorem

For any finite 2-connected simple graph `G` and three pairwise distinct vertices `a, b, c ∈ V`
that lie on no common cycle in `G`, there exists a `WatkinsMesnerDecomp G a b c` consisting of:
* disjoint nonempty vertex sets `B₁, B₂`, each either a singleton (`u₁ = u₂ = u₃`) or a
  2-connected set (`3 ≤ card`, `u₁, u₂, u₃` pairwise distinct);
* pairwise disjoint vertex sets `K₁, K₂, K₃ ⊆ (B₁ ∪ B₂)ᶜ` with `a ∈ K₁, b ∈ K₂, c ∈ K₃`;
* simple witness paths `pᵢ : uᵢ → wᵢ` passing through `aᵢ` with all internal vertices in `Kᵢ`;
* boundary isolation: every edge leaving `Kᵢ` enters `Kᵢ ∪ {uᵢ, wᵢ}`;
* Type-III cleanliness: if `3 ≤ B₁.card ∧ 3 ≤ B₂.card`, then `B₁ ∪ B₂ ∪ K₁ ∪ K₂ ∪ K₃ = univ`
  and every edge between `B₁` and `B₂` is one of `u₁w₁, u₂w₂, u₃w₃`.
-/

@[expose] public section

open SimpleGraph

namespace Erdos916Proofs

variable {V : Type*}

private lemma mem_of_eq {α : Type*} {a b : α} {l : List α} (hab : a = b) (ha : a ∈ l) : b ∈ l := hab ▸ ha

/-- Predicate asserting that some cycle in `G` contains all three vertices `a, b, c`. -/
def HasCycleThree (G : SimpleGraph V) (a b c : V) : Prop :=
  ∃ (u : V) (cy : G.Walk u u), cy.IsCycle ∧ a ∈ cy.support ∧ b ∈ cy.support ∧ c ∈ cy.support

lemma HasCycleThree.perm12 {G : SimpleGraph V} {a b c : V} (h : HasCycleThree G a b c) :
    HasCycleThree G b a c := by
  rcases h with ⟨u, cy, hcy, ha, hb, hc⟩; exact ⟨u, cy, hcy, hb, ha, hc⟩

lemma HasCycleThree.perm23 {G : SimpleGraph V} {a b c : V} (h : HasCycleThree G a b c) :
    HasCycleThree G a c b := by
  rcases h with ⟨u, cy, hcy, ha, hb, hc⟩; exact ⟨u, cy, hcy, ha, hc, hb⟩

/-- Split a cycle `cy` at two distinct vertices `t₁, t₂ ∈ cy.support` into two internally disjoint
simple paths `p₁, p₂ : G.Walk t₁ t₂` covering `cy.support`. -/
lemma cycle_split_at_two [DecidableEq V] {G : SimpleGraph V} {u t₁ t₂ : V}
    {cy : G.Walk u u} (hcy : cy.IsCycle) (ht₁ : t₁ ∈ cy.support) (ht₂ : t₂ ∈ cy.support)
    (h12 : t₁ ≠ t₂) :
    ∃ (p₁ p₂ : G.Walk t₁ t₂),
      p₁.IsPath ∧ p₂.IsPath ∧ 1 ≤ p₁.length ∧ 1 ≤ p₂.length ∧
      (∀ x, x ∈ cy.support ↔ x ∈ p₁.support ∨ x ∈ p₂.support) ∧
      (∀ x ∈ p₁.support, x ∈ p₂.support → x = t₁ ∨ x = t₂) := by
  let c' : G.Walk t₁ t₁ := cy.rotate t₁ ht₁
  have hc' : c'.IsCycle := hcy.rotate ht₁
  have hsup : ∀ x, x ∈ c'.support ↔ x ∈ cy.support := fun x =>
    Walk.mem_support_rotate_iff cy t₁ ht₁
  have ht₂' : t₂ ∈ c'.support := (hsup t₂).2 ht₂
  let p₁ : G.Walk t₁ t₂ := c'.takeUntil t₂ ht₂'
  let p₂r : G.Walk t₂ t₁ := c'.dropUntil t₂ ht₂'
  have hspec : p₁.append p₂r = c' := Walk.take_spec c' ht₂'
  have hlen1 : 1 ≤ p₁.length := by
    by_contra h0; exact h12 (@Walk.eq_of_length_eq_zero _ _ _ _ p₁ (Nat.eq_zero_of_not_pos h0))
  have hlen2 : 1 ≤ p₂r.length := by
    by_contra h0; exact h12 (@Walk.eq_of_length_eq_zero _ _ _ _ p₂r (Nat.eq_zero_of_not_pos h0)).symm
  have htail_nd : (p₁.support.tail ++ p₂r.support.tail).Nodup := by
    have hnd := hc'.support_nodup
    have hsp : c'.support.tail = p₁.support.tail ++ p₂r.support.tail := by
      rw [← hspec, Walk.support_append]
      cases hp : p₁ with
      | nil => simp [hp] at hlen1
      | cons _ _ => simp
    rwa [← hsp]
  have hp₁_path : p₁.IsPath := by
    rw [Walk.isPath_def]
    have ht1_nt : t₁ ∉ p₁.support.tail := by
      intro hm
      have ht1_p2t : t₁ ∈ p₂r.support.tail := by
        cases hc2 : p₂r with
        | nil => simp [hc2] at hlen2
        | cons _ q =>
          simp only [Walk.support_cons, List.tail_cons]
          exact Walk.end_mem_support q
      exact (List.nodup_append.1 htail_nd).2.2 t₁ hm t₁ ht1_p2t rfl
    cases hp : p₁ with
    | nil => simp [hp] at hlen1
    | cons _ _ =>
      rw [Walk.support_cons, List.nodup_cons]
      exact ⟨by simpa [hp] using ht1_nt, by simpa [hp] using (List.nodup_append.1 htail_nd).1⟩
  have hp₂r_path : p₂r.IsPath := by
    rw [Walk.isPath_def]
    have ht2_nt : t₂ ∉ p₂r.support.tail := by
      intro hm
      have ht2_p1t : t₂ ∈ p₁.support.tail := by
        cases hc1 : p₁ with
        | nil => simp [hc1] at hlen1
        | cons _ q =>
          simp only [Walk.support_cons, List.tail_cons]
          exact Walk.end_mem_support q
      exact (List.nodup_append.1 htail_nd).2.2 t₂ ht2_p1t t₂ hm rfl
    cases hc2 : p₂r with
    | nil => simp [hc2] at hlen2
    | cons _ _ =>
      rw [Walk.support_cons, List.nodup_cons]
      exact ⟨by simpa [hc2] using ht2_nt, by simpa [hc2] using (List.nodup_append.1 htail_nd).2.1⟩
  refine ⟨p₁, p₂r.reverse, hp₁_path, hp₂r_path.reverse, hlen1, by simpa using hlen2, ?_, ?_⟩
  · intro x
    rw [← hsup x, ← hspec, mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
  · intro x hx1 hx2
    rw [Walk.support_reverse, List.mem_reverse] at hx2
    by_cases hxt1 : x = t₁
    · exact Or.inl hxt1
    by_cases hxt2 : x = t₂
    · exact Or.inr hxt2
    have h1t : x ∈ p₁.support.tail := by
      cases hp : p₁ with
      | nil => simp [hp] at hx1; exact (hxt1 hx1).elim
      | cons _ _ =>
        rw [hp, Walk.support_cons, List.mem_cons] at hx1
        rcases hx1 with h | h; exact (hxt1 h).elim; simpa [hp] using h
    have h2t : x ∈ p₂r.support.tail := by
      cases hc2 : p₂r with
      | nil => simp [hc2] at hx2; exact (hxt2 hx2).elim
      | cons _ _ =>
        rw [hc2, Walk.support_cons, List.mem_cons] at hx2
        rcases hx2 with h | h; exact (hxt2 h).elim; simpa [hc2] using h
    exact ((List.nodup_append.1 htail_nd).2.2 x h1t x h2t rfl).elim

/-- Full Watkins–Mesner decomposition witnessing that `a, b, c` lie on no common cycle in `G`. -/
structure WatkinsMesnerDecomp [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b c : V) where
  B₁ : Finset V
  B₂ : Finset V
  K₁ : Finset V
  K₂ : Finset V
  K₃ : Finset V
  u₁ : V
  u₂ : V
  u₃ : V
  w₁ : V
  w₂ : V
  w₃ : V
  p₁ : G.Walk u₁ w₁
  p₂ : G.Walk u₂ w₂
  p₃ : G.Walk u₃ w₃
  hB₁_ne : B₁.Nonempty
  hB₂_ne : B₂.Nonempty
  hB12 : Disjoint B₁ B₂
  hK₁_a : a ∈ K₁
  hK₂_b : b ∈ K₂
  hK₃_c : c ∈ K₃
  hK12 : Disjoint K₁ K₂
  hK13 : Disjoint K₁ K₃
  hK23 : Disjoint K₂ K₃
  hK₁B₁ : Disjoint K₁ B₁
  hK₁B₂ : Disjoint K₁ B₂
  hK₂B₁ : Disjoint K₂ B₁
  hK₂B₂ : Disjoint K₂ B₂
  hK₃B₁ : Disjoint K₃ B₁
  hK₃B₂ : Disjoint K₃ B₂
  hu₁ : u₁ ∈ B₁
  hu₂ : u₂ ∈ B₁
  hu₃ : u₃ ∈ B₁
  hw₁ : w₁ ∈ B₂
  hw₂ : w₂ ∈ B₂
  hw₃ : w₃ ∈ B₂
  hB₁_shape : (B₁.card = 1 ∧ u₁ = u₂ ∧ u₂ = u₃) ∨
              (IsTwoConnectedSet G B₁ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃)
  hB₂_shape : (B₂.card = 1 ∧ w₁ = w₂ ∧ w₂ = w₃) ∨
              (IsTwoConnectedSet G B₂ ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃)
  hp₁_path : p₁.IsPath
  hp₂_path : p₂.IsPath
  hp₃_path : p₃.IsPath
  ha_p₁ : a ∈ p₁.support
  hb_p₂ : b ∈ p₂.support
  hc_p₃ : c ∈ p₃.support
  hp₁_in : ∀ x ∈ p₁.support, x = u₁ ∨ x = w₁ ∨ x ∈ K₁
  hp₂_in : ∀ x ∈ p₂.support, x = u₂ ∨ x = w₂ ∨ x ∈ K₂
  hp₃_in : ∀ x ∈ p₃.support, x = u₃ ∨ x = w₃ ∨ x ∈ K₃
  hbound₁ : ∀ x ∈ K₁, ∀ y, G.Adj x y → y ∈ K₁ ∨ y = u₁ ∨ y = w₁
  hbound₂ : ∀ x ∈ K₂, ∀ y, G.Adj x y → y ∈ K₂ ∨ y = u₂ ∨ y = w₂
  hbound₃ : ∀ x ∈ K₃, ∀ y, G.Adj x y → y ∈ K₃ ∨ y = u₃ ∨ y = w₃
  htype3_clean : 3 ≤ B₁.card → 3 ≤ B₂.card →
    B₁ ∪ B₂ ∪ K₁ ∪ K₂ ∪ K₃ = Finset.univ ∧
    (∀ x ∈ B₁, ∀ y ∈ B₂, G.Adj x y →
      (x = u₁ ∧ y = w₁) ∨ (x = u₂ ∧ y = w₂) ∨ (x = u₃ ∧ y = w₃))

/-- Clean uniqueness helper for `takeUntil` / `dropUntil` along a simple path: if `q` precedes or
equals `x` (i.e. `q ∈ p.takeUntil x`), then `x ∈ p.dropUntil q`, and vice versa. -/
private lemma takeUntil_dropUntil_order [DecidableEq V] {G : SimpleGraph V}
    {u w x q : V} {p : G.Walk u w} (hp : p.IsPath) (hx : x ∈ p.support)
    (hqp : q ∈ p.support) :
    (q ∈ (p.takeUntil x hx).support → x ∈ (p.dropUntil q hqp).support) ∧
    (q ∈ (p.dropUntil x hx).support → x ∈ (p.takeUntil q hqp).support) ∧
    (q ≠ u → u ∉ (p.dropUntil q hqp).support) ∧
    (q ≠ w → w ∉ (p.takeUntil q hqp).support) := by
  have hnd : ((p.takeUntil q hqp).support ++ (p.dropUntil q hqp).support.tail).Nodup := by
    rw [← Walk.support_append, Walk.take_spec p hqp]; exact hp.support_nodup
  have hu_not : q ≠ u → u ∉ (p.dropUntil q hqp).support := fun hqu hu_d => by
    have htail : u ∈ (p.dropUntil q hqp).support.tail := by
      cases hc : p.dropUntil q hqp with
      | nil => simp [hc] at hu_d; exact (hqu hu_d.symm).elim
      | cons _ _ =>
        rw [hc, Walk.support_cons, List.mem_cons] at hu_d
        rcases hu_d with h | h; exact (hqu h.symm).elim; simpa [hc] using h
    exact (List.nodup_append.1 hnd).2.2 u (Walk.start_mem_support _) u htail rfl
  have hw_not : q ≠ w → w ∉ (p.takeUntil q hqp).support := fun hqw hw_t => by
    have htail : w ∈ (p.dropUntil q hqp).support.tail := by
      cases hc : p.dropUntil q hqp with
      | nil => exact (hqw rfl).elim
      | cons _ r => simp only [Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support r
    exact (List.nodup_append.1 hnd).2.2 w hw_t w htail rfl
  -- Prove `mem_takeUntil` directly by induction on `p` (5 lines, zero circularity!).
  have hfwd : ∀ {a b : V} (r : G.Walk a b), r.IsPath → ∀ (hx' : x ∈ r.support) (hq' : q ∈ r.support),
      (q ∈ (r.takeUntil x hx').support → x ∈ (r.dropUntil q hq').support) ∧
      (q ∈ (r.dropUntil x hx').support → x ∈ (r.takeUntil q hq').support) := by
    intro a b r hr hx' hq'
    induction r with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hx' hq'
      subst hx'; subst hq'; exact ⟨fun _ => by simp, fun _ => by simp⟩
    | @cons a₁ b₁ c₁ h rest ih =>
      have hr' : rest.IsPath := (Walk.isPath_def _).2 (List.nodup_cons.1 hr.support_nodup).2
      have ha_nrest : a₁ ∉ rest.support := (List.nodup_cons.1 hr.support_nodup).1
      by_cases hax : a₁ = x
      · subst x
        by_cases haq : a₁ = q
        · subst q
          exact ⟨fun _ => by simp [Walk.dropUntil_first], fun _ => by simp [Walk.takeUntil_first]⟩
        · have hq_r : q ∈ rest.support := by
            simp only [Walk.support_cons, List.mem_cons] at hq'; exact hq'.resolve_left (Ne.symm haq)
          exact ⟨fun ht => by simp [Walk.takeUntil_first] at ht; exact (haq ht.symm).elim,
            fun _ => by
              have : (Walk.cons h rest).takeUntil q hq' = Walk.cons h (rest.takeUntil q hq_r) := by
                simp only [Walk.takeUntil, dite_eq_right haq]
              rw [this]; exact Walk.start_mem_support _⟩
      · by_cases haq : a₁ = q
        · subst q
          exact ⟨fun _ => by simpa [Walk.dropUntil_first] using hx',
            fun hd => by
              have hdu : (Walk.cons h rest).dropUntil x hx' = rest.dropUntil x (by
                simp only [Walk.support_cons, List.mem_cons] at hx'; exact hx'.resolve_left (Ne.symm hax)) := by
                simp only [Walk.dropUntil, dite_eq_right hax]
              rw [hdu] at hd
              exact (ha_nrest (Walk.support_dropUntil_subset_support _ _ hd)).elim⟩
        · have hx_r : x ∈ rest.support := by
            simp only [Walk.support_cons, List.mem_cons] at hx'; exact hx'.resolve_left (Ne.symm hax)
          have hq_r : q ∈ rest.support := by
            simp only [Walk.support_cons, List.mem_cons] at hq'; exact hq'.resolve_left (Ne.symm haq)
          have ⟨i1, i2⟩ := ih hr' hx_r hq_r
          refine ⟨fun ht => ?_, fun hd => ?_⟩
          · have htx : (Walk.cons h rest).takeUntil x hx' = Walk.cons h (rest.takeUntil x hx_r) := by
              simp only [Walk.takeUntil, dite_eq_right hax]
            have hdq : (Walk.cons h rest).dropUntil q hq' = rest.dropUntil q hq_r := by
              simp only [Walk.dropUntil, dite_eq_right haq]
            rw [htx, Walk.support_cons, List.mem_cons] at ht
            rw [hdq]
            exact i1 (ht.resolve_left (Ne.symm haq))
          · have hdx : (Walk.cons h rest).dropUntil x hx' = rest.dropUntil x hx_r := by
              simp only [Walk.dropUntil, dite_eq_right hax]
            have htq : (Walk.cons h rest).takeUntil q hq' = Walk.cons h (rest.takeUntil q hq_r) := by
              simp only [Walk.takeUntil, dite_eq_right haq]
            rw [hdx] at hd
            rw [htq, Walk.support_cons, List.mem_cons]
            exact Or.inr (i2 hd)
  have ⟨h1, h2⟩ := hfwd p hp hx hqp
  exact ⟨h1, h2, hu_not, hw_not⟩

/-- Core structure maximized during the proof of Watkins–Mesner. -/
private structure WMCore [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a₁ a₂ a₃ : V) where
  B₁ : Finset V
  B₂ : Finset V
  u₁ : V
  u₂ : V
  u₃ : V
  w₁ : V
  w₂ : V
  w₃ : V
  p₁ : G.Walk u₁ w₁
  p₂ : G.Walk u₂ w₂
  p₃ : G.Walk u₃ w₃
  hB₁_ne : B₁.Nonempty
  hB₂_ne : B₂.Nonempty
  hB12 : Disjoint B₁ B₂
  hu₁ : u₁ ∈ B₁
  hu₂ : u₂ ∈ B₁
  hu₃ : u₃ ∈ B₁
  hw₁ : w₁ ∈ B₂
  hw₂ : w₂ ∈ B₂
  hw₃ : w₃ ∈ B₂
  hB₁_shape : (B₁.card = 1 ∧ u₁ = u₂ ∧ u₂ = u₃) ∨
              (IsTwoConnectedSet G B₁ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃)
  hB₂_shape : (B₂.card = 1 ∧ w₁ = w₂ ∧ w₂ = w₃) ∨
              (IsTwoConnectedSet G B₂ ∧ w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃)
  hp₁ : p₁.IsPath
  hp₂ : p₂.IsPath
  hp₃ : p₃.IsPath
  ha₁ : a₁ ∈ p₁.support
  ha₂ : a₂ ∈ p₂.support
  ha₃ : a₃ ∈ p₃.support
  ha₁_out : a₁ ∉ B₁ ∧ a₁ ∉ B₂
  ha₂_out : a₂ ∉ B₁ ∧ a₂ ∉ B₂
  ha₃_out : a₃ ∉ B₁ ∧ a₃ ∉ B₂
  hp₁_B₁ : ∀ x ∈ p₁.support, x ∈ B₁ → x = u₁
  hp₁_B₂ : ∀ x ∈ p₁.support, x ∈ B₂ → x = w₁
  hp₂_B₁ : ∀ x ∈ p₂.support, x ∈ B₁ → x = u₂
  hp₂_B₂ : ∀ x ∈ p₂.support, x ∈ B₂ → x = w₂
  hp₃_B₁ : ∀ x ∈ p₃.support, x ∈ B₁ → x = u₃
  hp₃_B₂ : ∀ x ∈ p₃.support, x ∈ B₂ → x = w₃
  h12 : ∀ x ∈ p₁.support, x ∈ p₂.support → x ∈ B₁ ∨ x ∈ B₂
  h13 : ∀ x ∈ p₁.support, x ∈ p₃.support → x ∈ B₁ ∨ x ∈ B₂
  h23 : ∀ x ∈ p₂.support, x ∈ p₃.support → x ∈ B₁ ∨ x ∈ B₂

private def WMCore.metric [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : ℕ :=
  (if 3 ≤ W.B₁.card then 2 * Fintype.card V else 0) +
  (if 3 ≤ W.B₂.card then 2 * Fintype.card V else 0) +
  W.B₁.card + W.B₂.card

private lemma WMCore.metric_le [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : W.metric ≤ 5 * Fintype.card V := by
  have h1 : W.B₁.card + W.B₂.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint W.hB12]
    exact Finset.card_le_univ _
  dsimp only [WMCore.metric]
  split_ifs <;> omega

private def WMCore.swap [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : WMCore G a₁ a₂ a₃ where
  B₁ := W.B₂
  B₂ := W.B₁
  u₁ := W.w₁
  u₂ := W.w₂
  u₃ := W.w₃
  w₁ := W.u₁
  w₂ := W.u₂
  w₃ := W.u₃
  p₁ := W.p₁.reverse
  p₂ := W.p₂.reverse
  p₃ := W.p₃.reverse
  hB₁_ne := W.hB₂_ne
  hB₂_ne := W.hB₁_ne
  hB12 := W.hB12.symm
  hu₁ := W.hw₁
  hu₂ := W.hw₂
  hu₃ := W.hw₃
  hw₁ := W.hu₁
  hw₂ := W.hu₂
  hw₃ := W.hu₃
  hB₁_shape := W.hB₂_shape
  hB₂_shape := W.hB₁_shape
  hp₁ := W.hp₁.reverse
  hp₂ := W.hp₂.reverse
  hp₃ := W.hp₃.reverse
  ha₁ := by simpa [Walk.support_reverse] using W.ha₁
  ha₂ := by simpa [Walk.support_reverse] using W.ha₂
  ha₃ := by simpa [Walk.support_reverse] using W.ha₃
  ha₁_out := W.ha₁_out.symm
  ha₂_out := W.ha₂_out.symm
  ha₃_out := W.ha₃_out.symm
  hp₁_B₁ := fun x hx => W.hp₁_B₂ x (by simpa [Walk.support_reverse] using hx)
  hp₁_B₂ := fun x hx => W.hp₁_B₁ x (by simpa [Walk.support_reverse] using hx)
  hp₂_B₁ := fun x hx => W.hp₂_B₂ x (by simpa [Walk.support_reverse] using hx)
  hp₂_B₂ := fun x hx => W.hp₂_B₁ x (by simpa [Walk.support_reverse] using hx)
  hp₃_B₁ := fun x hx => W.hp₃_B₂ x (by simpa [Walk.support_reverse] using hx)
  hp₃_B₂ := fun x hx => W.hp₃_B₁ x (by simpa [Walk.support_reverse] using hx)
  h12 := fun x hx1 hx2 => (W.h12 x (by simpa [Walk.support_reverse] using hx1)
    (by simpa [Walk.support_reverse] using hx2)).symm
  h13 := fun x hx1 hx3 => (W.h13 x (by simpa [Walk.support_reverse] using hx1)
    (by simpa [Walk.support_reverse] using hx3)).symm
  h23 := fun x hx2 hx3 => (W.h23 x (by simpa [Walk.support_reverse] using hx2)
    (by simpa [Walk.support_reverse] using hx3)).symm

private lemma WMCore.swap_metric [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : W.swap.metric = W.metric := by
  simp only [WMCore.metric, WMCore.swap]
  by_cases h1 : 3 ≤ W.B₁.card <;> by_cases h2 : 3 ≤ W.B₂.card <;> simp [h1, h2] <;> omega

private def WMCore.perm12 [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : WMCore G a₂ a₁ a₃ where
  B₁ := W.B₁; B₂ := W.B₂
  u₁ := W.u₂; u₂ := W.u₁; u₃ := W.u₃
  w₁ := W.w₂; w₂ := W.w₁; w₃ := W.w₃
  p₁ := W.p₂; p₂ := W.p₁; p₃ := W.p₃
  hB₁_ne := W.hB₁_ne; hB₂_ne := W.hB₂_ne; hB12 := W.hB12
  hu₁ := W.hu₂; hu₂ := W.hu₁; hu₃ := W.hu₃
  hw₁ := W.hw₂; hw₂ := W.hw₁; hw₃ := W.hw₃
  hB₁_shape := W.hB₁_shape.imp
    (fun ⟨h1, h12, h23⟩ => ⟨h1, h12.symm, h12.trans h23⟩)
    (fun ⟨h2, h12, h13, h23⟩ => ⟨h2, h12.symm, h23, h13⟩)
  hB₂_shape := W.hB₂_shape.imp
    (fun ⟨h1, h12, h23⟩ => ⟨h1, h12.symm, h12.trans h23⟩)
    (fun ⟨h2, h12, h13, h23⟩ => ⟨h2, h12.symm, h23, h13⟩)
  hp₁ := W.hp₂; hp₂ := W.hp₁; hp₃ := W.hp₃
  ha₁ := W.ha₂; ha₂ := W.ha₁; ha₃ := W.ha₃
  ha₁_out := W.ha₂_out; ha₂_out := W.ha₁_out; ha₃_out := W.ha₃_out
  hp₁_B₁ := W.hp₂_B₁; hp₁_B₂ := W.hp₂_B₂
  hp₂_B₁ := W.hp₁_B₁; hp₂_B₂ := W.hp₁_B₂
  hp₃_B₁ := W.hp₃_B₁; hp₃_B₂ := W.hp₃_B₂
  h12 := fun x hx1 hx2 => W.h12 x hx2 hx1
  h13 := W.h23; h23 := W.h13

private def WMCore.perm23 [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : WMCore G a₁ a₃ a₂ where
  B₁ := W.B₁; B₂ := W.B₂
  u₁ := W.u₁; u₂ := W.u₃; u₃ := W.u₂
  w₁ := W.w₁; w₂ := W.w₃; w₃ := W.w₂
  p₁ := W.p₁; p₂ := W.p₃; p₃ := W.p₂
  hB₁_ne := W.hB₁_ne; hB₂_ne := W.hB₂_ne; hB12 := W.hB12
  hu₁ := W.hu₁; hu₂ := W.hu₃; hu₃ := W.hu₂
  hw₁ := W.hw₁; hw₂ := W.hw₃; hw₃ := W.hw₂
  hB₁_shape := W.hB₁_shape.imp
    (fun ⟨h1, h12, h23⟩ => ⟨h1, h12.trans h23, h23.symm⟩)
    (fun ⟨h2, h12, h13, h23⟩ => ⟨h2, h13, h12, h23.symm⟩)
  hB₂_shape := W.hB₂_shape.imp
    (fun ⟨h1, h12, h23⟩ => ⟨h1, h12.trans h23, h23.symm⟩)
    (fun ⟨h2, h12, h13, h23⟩ => ⟨h2, h13, h12, h23.symm⟩)
  hp₁ := W.hp₁; hp₂ := W.hp₃; hp₃ := W.hp₂
  ha₁ := W.ha₁; ha₂ := W.ha₃; ha₃ := W.ha₂
  ha₁_out := W.ha₁_out; ha₂_out := W.ha₃_out; ha₃_out := W.ha₂_out
  hp₁_B₁ := W.hp₁_B₁; hp₁_B₂ := W.hp₁_B₂
  hp₂_B₁ := W.hp₃_B₁; hp₂_B₂ := W.hp₃_B₂
  hp₃_B₁ := W.hp₂_B₁; hp₃_B₂ := W.hp₂_B₂
  h12 := W.h13; h13 := W.h12
  h23 := fun x hx1 hx2 => W.h23 x hx2 hx1

private lemma WMCore.perm12_metric [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : W.perm12.metric = W.metric := rfl

private lemma WMCore.perm23_metric [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : W.perm23.metric = W.metric := rfl

private lemma WMCore.hasPathB₁ [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) {x y : V} (hx : x ∈ W.B₁) (hy : y ∈ W.B₁) :
    HasPathIn G (W.B₁ : Set V) x y := by
  rcases W.hB₁_shape with ⟨h1, _⟩ | ⟨h2, _⟩
  · rcases Finset.card_eq_one.1 h1 with ⟨z, hz⟩
    rw [hz] at hx hy
    simp only [Finset.mem_singleton] at hx hy; subst hx; subst hy
    exact HasPathIn.refl (by simp [hz])
  · by_cases hxy : x = y
    · subst hxy; exact HasPathIn.refl hx
    · obtain ⟨z, hz⟩ : ((W.B₁.erase x).erase y).Nonempty := by
        apply Finset.card_pos.1
        have h1' : (W.B₁.erase x).card = W.B₁.card - 1 := Finset.card_erase_of_mem hx
        have h2' := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩)
        have := h2.1; omega
      have hzy : z ≠ y := (Finset.mem_erase.1 hz).1
      have hzx_m : z ∈ W.B₁.erase x := Finset.mem_of_mem_erase hz
      have hzx : z ≠ x := (Finset.mem_erase.1 hzx_m).1
      have hzB : z ∈ W.B₁ := Finset.mem_of_mem_erase hzx_m
      exact ((h2.2 z hzB).2 x (Finset.mem_erase.2 ⟨hzx.symm, hx⟩)
        y (Finset.mem_erase.2 ⟨hzy.symm, hy⟩)).mono (fun w hw => Finset.mem_of_mem_erase hw)

private lemma WMCore.hasPathB₂ [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) {x y : V} (hx : x ∈ W.B₂) (hy : y ∈ W.B₂) :
    HasPathIn G (W.B₂ : Set V) x y := W.swap.hasPathB₁ hx hy

private def WMCore.coreSet [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : Finset V :=
  W.B₁ ∪ W.B₂ ∪ W.p₁.support.toFinset ∪ W.p₂.support.toFinset ∪ W.p₃.support.toFinset

private lemma WMCore.swap_coreSet [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : W.swap.coreSet = W.coreSet := by
  ext x; simp [WMCore.coreSet, WMCore.swap, Walk.support_reverse]; tauto

private lemma WMCore.perm12_coreSet [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : W.perm12.coreSet = W.coreSet := by
  ext x; simp [WMCore.coreSet, WMCore.perm12]; tauto

private lemma WMCore.perm23_coreSet [Fintype V] [DecidableEq V] {G : SimpleGraph V} {a₁ a₂ a₃ : V}
    (W : WMCore G a₁ a₂ a₃) : W.perm23.coreSet = W.coreSet := by
  ext x; simp [WMCore.coreSet, WMCore.perm23]; tauto

/-- Helper: `q ∈ (p.reverse.takeUntil a).support ↔ q ∈ (p.dropUntil a).support` for a simple path. -/
private lemma mem_takeUntil_reverse_iff [DecidableEq V] {G : SimpleGraph V}
    {u w a q : V} {p : G.Walk u w} (hp : p.IsPath) (ha : a ∈ p.support)
    (_hq : q ∈ p.support) :
    let har : a ∈ p.reverse.support := by simpa [Walk.support_reverse] using ha
    (q ∈ (p.reverse.takeUntil a har).support ↔ q ∈ (p.dropUntil a ha).support) ∧
    (q ∈ (p.reverse.dropUntil a har).support ↔ q ∈ (p.takeUntil a ha).support) := by
  intro har
  have hsplit_r : (p.dropUntil a ha).reverse.append (p.takeUntil a ha).reverse = p.reverse := by
    rw [← Walk.reverse_append, Walk.take_spec p ha]
  have h1 : ∀ {x y z : V} (s₁ : G.Walk x z) (s₂ : G.Walk z y), (s₁.append s₂).IsPath →
      (s₁.append s₂).takeUntil z ((mem_support_append_iff s₁ s₂ z).2 (Or.inl (Walk.end_mem_support s₁))) = s₁ := by
    intro x y z s₁
    induction s₁ with
    | nil => intro s₂ _; simp [Walk.takeUntil_first]
    | @cons x₁ z₁ a₁ h rest ih =>
      intro s₂ hs
      have ha_ne : x₁ ≠ a₁ := fun heq => by
        subst x₁
        have hnd := hs.support_nodup
        simp only [Walk.cons_append, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 ((mem_support_append_iff rest s₂ a₁).2 (Or.inl (Walk.end_mem_support rest)))
      have hs' : (rest.append s₂).IsPath :=
        (Walk.isPath_def _).2 (List.nodup_cons.1 (by simpa [Walk.cons_append] using hs.support_nodup)).2
      simp only [Walk.cons_append, Walk.takeUntil, dite_eq_right ha_ne]
      exact congrArg (Walk.cons h) (ih s₂ hs')
  have h2 : ∀ {x y z : V} (s₁ : G.Walk x z) (s₂ : G.Walk z y), (s₁.append s₂).IsPath →
      (s₁.append s₂).dropUntil z ((mem_support_append_iff s₁ s₂ z).2 (Or.inl (Walk.end_mem_support s₁))) = s₂ := by
    intro x y z s₁
    induction s₁ with
    | nil => intro s₂ _; simp [Walk.dropUntil_first]
    | @cons x₁ z₁ a₁ h rest ih =>
      intro s₂ hs
      have ha_ne : x₁ ≠ a₁ := fun heq => by
        subst x₁
        have hnd := hs.support_nodup
        simp only [Walk.cons_append, Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 ((mem_support_append_iff rest s₂ a₁).2 (Or.inl (Walk.end_mem_support rest)))
      have hs' : (rest.append s₂).IsPath :=
        (Walk.isPath_def _).2 (List.nodup_cons.1 (by simpa [Walk.cons_append] using hs.support_nodup)).2
      simp only [Walk.cons_append, Walk.dropUntil, dite_eq_right ha_ne]
      exact ih s₂ hs'
  have hpr : ((p.dropUntil a ha).reverse.append (p.takeUntil a ha).reverse).IsPath := by
    rw [hsplit_r]; exact hp.reverse
  have htake_eq : p.reverse.takeUntil a har = (p.dropUntil a ha).reverse := by
    have := h1 (p.dropUntil a ha).reverse (p.takeUntil a ha).reverse hpr
    simpa [hsplit_r] using this
  have hdrop_eq : p.reverse.dropUntil a har = (p.takeUntil a ha).reverse := by
    have := h2 (p.dropUntil a ha).reverse (p.takeUntil a ha).reverse hpr
    simpa [hsplit_r] using this
  simp [htake_eq, hdrop_eq, Walk.support_reverse]

/-- Build a cycle through `a₁, a₂, a₃` from a path `Q` connecting `q₁ ∈ p₁[u₁, a₁]` to
`q₂ ∈ p₂[a₂, w₂]` internally disjoint from `W.coreSet`. -/
private lemma wmCore_cycle_of_cross [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ a₃ : V} (W : WMCore G a₁ a₂ a₃)
    {q₁ q₂ : V} (hq₁ : q₁ ∈ (W.p₁.takeUntil a₁ W.ha₁).support)
    (hq₂ : q₂ ∈ (W.p₂.dropUntil a₂ W.ha₂).support)
    (hq₁_nB : q₁ ∉ W.B₁ ∧ q₁ ∉ W.B₂) (hq₂_nB : q₂ ∉ W.B₁ ∧ q₂ ∉ W.B₂)
    (Q : G.Walk q₁ q₂) (hQ : Q.IsPath)
    (hQ_int : ∀ x ∈ Q.support, x ∈ W.coreSet → x = q₁ ∨ x = q₂) :
    HasCycleThree G a₁ a₂ a₃ := by
  have hq₁_p₁ : q₁ ∈ W.p₁.support := Walk.support_takeUntil_subset_support W.p₁ W.ha₁ hq₁
  have hq₂_p₂ : q₂ ∈ W.p₂.support := Walk.support_dropUntil_subset_support W.p₂ W.ha₂ hq₂
  have hord₁ := takeUntil_dropUntil_order W.hp₁ W.ha₁ hq₁_p₁
  have hord₂ := takeUntil_dropUntil_order W.hp₂ W.ha₂ hq₂_p₂
  have ha₁_s₁ : a₁ ∈ (W.p₁.dropUntil q₁ hq₁_p₁).support := hord₁.1 hq₁
  have ha₂_s₂ : a₂ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support := hord₂.2.1 hq₂
  have hq₁_nu₁ : q₁ ≠ W.u₁ := fun h => hq₁_nB.1 (h ▸ W.hu₁)
  have hq₂_nw₂ : q₂ ≠ W.w₂ := fun h => hq₂_nB.2 (h ▸ W.hw₂)
  have hu₁_ns₁ : W.u₁ ∉ (W.p₁.dropUntil q₁ hq₁_p₁).support := hord₁.2.2.1 hq₁_nu₁
  have hw₂_ns₂ : W.w₂ ∉ (W.p₂.takeUntil q₂ hq₂_p₂).support := hord₂.2.2.2 hq₂_nw₂
  obtain ⟨r₁, hr₁, hr₁S⟩ := W.hasPathB₁ W.hu₃ W.hu₂
  obtain ⟨r₂, hr₂, hr₂S⟩ := W.hasPathB₂ W.hw₁ W.hw₃
  let s₂ : G.Walk W.u₂ q₂ := W.p₂.takeUntil q₂ hq₂_p₂
  let s₁ : G.Walk q₁ W.w₁ := W.p₁.dropUntil q₁ hq₁_p₁
  let seg1 : G.Walk W.u₃ q₂ := r₁.append s₂
  have hseg1 : seg1.IsPath := isPath_append_of_inter hr₁ (W.hp₂.takeUntil hq₂_p₂)
    (fun x hx1 hx2 => W.hp₂_B₁ x (Walk.support_takeUntil_subset_support _ _ hx2) (hr₁S x hx1))
  let seg2 : G.Walk q₂ W.w₁ := Q.reverse.append s₁
  have hseg2 : seg2.IsPath := isPath_append_of_inter hQ.reverse (W.hp₁.dropUntil hq₁_p₁)
    (fun x hx1 hx2 => by
      have hxQ : x ∈ Q.support := by simpa [Walk.support_reverse] using hx1
      have hxp1 : x ∈ W.p₁.support := Walk.support_dropUntil_subset_support _ _ hx2
      have hxc : x ∈ W.coreSet := by simp [WMCore.coreSet, hxp1]
      rcases hQ_int x hxQ hxc with hx_eq | hx_eq
      · exact hx_eq
      · subst x
        exfalso
        rcases W.h12 q₂ hxp1 hq₂_p₂ with h | h
        · exact hq₂_nB.1 h
        · exact hq₂_nB.2 h)
  let segA : G.Walk W.u₃ W.w₁ := seg1.append seg2
  have hsegA : segA.IsPath := isPath_append_of_inter hseg1 hseg2 (fun x hx1 hx2 => by
    rcases (mem_support_append_iff _ _ x).1 hx1 with h_r1 | h_s2 <;>
    rcases (mem_support_append_iff _ _ x).1 hx2 with h_Q | h_s1
    · have hxc : x ∈ W.coreSet := by simp [WMCore.coreSet, Finset.mem_coe.1 (hr₁S x h_r1)]
      rcases hQ_int x (by simpa [Walk.support_reverse] using h_Q) hxc with hx_eq | hx_eq <;> subst x
      · exact (hq₁_nB.1 (hr₁S q₁ h_r1)).elim
      · exact (hq₂_nB.1 (hr₁S q₂ h_r1)).elim
    · have hxp1 : x ∈ W.p₁.support := Walk.support_dropUntil_subset_support W.p₁ hq₁_p₁ (show _ ∈ (W.p₁.dropUntil q₁ hq₁_p₁).support from h_s1)
      have hxu1 := W.hp₁_B₁ x hxp1 (hr₁S x h_r1)
      exact (hu₁_ns₁ (mem_of_eq (hxu1) h_s1)).elim
    · have hxp2 : x ∈ W.p₂.support := Walk.support_takeUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support from h_s2)
      have hxc : x ∈ W.coreSet := by simp [WMCore.coreSet, hxp2]
      rcases hQ_int x (by simpa [Walk.support_reverse] using h_Q) hxc with hx_eq | hx_eq
      · subst x
        rcases W.h12 q₁ hq₁_p₁ hxp2 with h | h
        · exact (hq₁_nB.1 h).elim
        · exact (hq₁_nB.2 h).elim
      · exact hx_eq
    · have hxp1 : x ∈ W.p₁.support := Walk.support_dropUntil_subset_support W.p₁ hq₁_p₁ (show _ ∈ (W.p₁.dropUntil q₁ hq₁_p₁).support from h_s1)
      have hxp2 : x ∈ W.p₂.support := Walk.support_takeUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support from h_s2)
      rcases W.h12 x hxp1 hxp2 with h | h
      · have hxu1 := W.hp₁_B₁ x hxp1 h
        exact (hu₁_ns₁ (mem_of_eq (hxu1) h_s1)).elim
      · have hxw2 := W.hp₂_B₂ x hxp2 h
        exact (hw₂_ns₂ (mem_of_eq (hxw2) h_s2)).elim)
  let segB : G.Walk W.w₁ W.u₃ := r₂.append W.p₃.reverse
  have hsegB : segB.IsPath := isPath_append_of_inter hr₂ W.hp₃.reverse
    (fun x hx1 hx2 => W.hp₃_B₂ x (by simpa [Walk.support_reverse] using hx2) (hr₂S x hx1))
  have hne : W.u₃ ≠ W.w₁ := fun heq => Finset.disjoint_left.1 W.hB12 W.hu₃ (heq ▸ W.hw₁)
  have hlen : 3 ≤ segA.length + segB.length := by
    have h1 : 1 ≤ Q.length := by
      by_contra h0
      have hqeq : q₁ = q₂ := @Walk.eq_of_length_eq_zero _ _ _ _ Q (by omega)
      subst q₂
      rcases W.h12 q₁ hq₁_p₁ hq₂_p₂ with h | h
      · exact hq₁_nB.1 h
      · exact hq₁_nB.2 h
    have h2 : 1 ≤ W.p₃.length := by
      by_contra h0
      have := @Walk.eq_of_length_eq_zero _ _ _ _ W.p₃ (by omega)
      exact Finset.disjoint_left.1 W.hB12 W.hu₃ (this ▸ W.hw₃)
    have h3 : 1 ≤ s₂.length := by
      by_contra h0
      have := @Walk.eq_of_length_eq_zero _ _ _ _ s₂ (by omega)
      exact hq₂_nB.1 (this ▸ W.hu₂)
    simp only [segA, segB, seg1, seg2, Walk.length_append, Walk.length_reverse]
    omega
  have hcy : (segA.append segB).IsCycle :=
    isCycle_append_of_inter hsegA hsegB hne hlen (fun x hxA hxB => by
      rcases (mem_support_append_iff _ _ x).1 hxB with h_r2 | h_p3
      · have hxB2 : x ∈ W.B₂ := hr₂S x h_r2
        rcases (mem_support_append_iff _ _ x).1 hxA with h1 | h2
        · rcases (mem_support_append_iff _ _ x).1 h1 with h_r1 | h_s2
          · exact (Finset.disjoint_left.1 W.hB12 (hr₁S x h_r1) hxB2).elim
          · have hxp2 : x ∈ W.p₂.support := Walk.support_takeUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support from h_s2)
            have hxw2 := W.hp₂_B₂ x hxp2 hxB2
            exact (hw₂_ns₂ (mem_of_eq (hxw2) h_s2)).elim
        · rcases (mem_support_append_iff _ _ x).1 h2 with h_Q | h_s1
          · have hxc : x ∈ W.coreSet := by simp [WMCore.coreSet, hxB2]
            rcases hQ_int x (by simpa [Walk.support_reverse] using h_Q) hxc with hx_eq | hx_eq <;> subst x
            · exact (hq₁_nB.2 hxB2).elim
            · exact (hq₂_nB.2 hxB2).elim
          · exact Or.inr (W.hp₁_B₂ x (Walk.support_dropUntil_subset_support W.p₁ hq₁_p₁ (show _ ∈ (W.p₁.dropUntil q₁ hq₁_p₁).support from h_s1)) hxB2)
      · have hxp3 : x ∈ W.p₃.support := by simpa [Walk.support_reverse] using h_p3
        rcases (mem_support_append_iff _ _ x).1 hxA with h1 | h2
        · rcases (mem_support_append_iff _ _ x).1 h1 with h_r1 | h_s2
          · exact Or.inl (W.hp₃_B₁ x hxp3 (hr₁S x h_r1))
          · have hxp2 : x ∈ W.p₂.support := Walk.support_takeUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support from h_s2)
            rcases W.h23 x hxp2 hxp3 with hB1 | hB2
            · exact Or.inl (W.hp₃_B₁ x hxp3 hB1)
            · have hxw2 := W.hp₂_B₂ x hxp2 hB2
              exact (hw₂_ns₂ (mem_of_eq (hxw2) h_s2)).elim
        · rcases (mem_support_append_iff _ _ x).1 h2 with h_Q | h_s1
          · have hxc : x ∈ W.coreSet := by simp [WMCore.coreSet, hxp3]
            rcases hQ_int x (by simpa [Walk.support_reverse] using h_Q) hxc with hx_eq | hx_eq <;> subst x
            · rcases W.h13 q₁ hq₁_p₁ hxp3 with h | h
              · exact (hq₁_nB.1 h).elim
              · exact (hq₁_nB.2 h).elim
            · rcases W.h23 q₂ hq₂_p₂ hxp3 with h | h
              · exact (hq₂_nB.1 h).elim
              · exact (hq₂_nB.2 h).elim
          · have hxp1 : x ∈ W.p₁.support := Walk.support_dropUntil_subset_support W.p₁ hq₁_p₁ (show _ ∈ (W.p₁.dropUntil q₁ hq₁_p₁).support from h_s1)
            rcases W.h13 x hxp1 hxp3 with hB1 | hB2
            · have hxu1 := W.hp₁_B₁ x hxp1 hB1
              exact (hu₁_ns₁ (mem_of_eq (hxu1) h_s1)).elim
            · exact Or.inr (W.hp₁_B₂ x hxp1 hB2))
  refine ⟨W.u₃, segA.append segB, hcy, ?_, ?_, ?_⟩
  · exact (mem_support_append_iff _ _ a₁).2 (Or.inl ((mem_support_append_iff _ _ a₁).2
      (Or.inr ((mem_support_append_iff _ _ a₁).2 (Or.inr ha₁_s₁)))))
  · exact (mem_support_append_iff _ _ a₂).2 (Or.inl ((mem_support_append_iff _ _ a₂).2
      (Or.inl ((mem_support_append_iff _ _ a₂).2 (Or.inr ha₂_s₂)))))
  · exact (mem_support_append_iff _ _ a₃).2 (Or.inr ((mem_support_append_iff _ _ a₃).2
      (Or.inr (by simpa [Walk.support_reverse] using W.ha₃))))

/-- If `q₁ ∈ p₁[u₁, a₁)` and `q₂ ∈ p₂[u₂, a₂)` (outside `B₁ ∪ B₂`) are linked by a simple path `Q`
internally disjoint from `W.coreSet`, we can strictly enlarge `W.metric`. -/
private lemma wmCore_grow_B1_of_pair [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ a₃ : V} (W : WMCore G a₁ a₂ a₃)
    {q₁ q₂ : V} (hq₁ : q₁ ∈ (W.p₁.takeUntil a₁ W.ha₁).support)
    (hq₂ : q₂ ∈ (W.p₂.takeUntil a₂ W.ha₂).support)
    (hq₁_na : q₁ ≠ a₁) (hq₂_na : q₂ ≠ a₂)
    (hq₁_nB : q₁ ∉ W.B₁ ∧ q₁ ∉ W.B₂) (hq₂_nB : q₂ ∉ W.B₁ ∧ q₂ ∉ W.B₂)
    (Q : G.Walk q₁ q₂) (hQ : Q.IsPath)
    (hQ_int : ∀ x ∈ Q.support, x ∈ W.coreSet → x = q₁ ∨ x = q₂) :
    ∃ W' : WMCore G a₁ a₂ a₃, W.metric < W'.metric := by
  have hq₁_p₁ : q₁ ∈ W.p₁.support := Walk.support_takeUntil_subset_support W.p₁ W.ha₁ hq₁
  have hq₂_p₂ : q₂ ∈ W.p₂.support := Walk.support_takeUntil_subset_support W.p₂ W.ha₂ hq₂
  have hord₁ := takeUntil_dropUntil_order W.hp₁ W.ha₁ hq₁_p₁
  have hord₂ := takeUntil_dropUntil_order W.hp₂ W.ha₂ hq₂_p₂
  have ha₁_d₁ : a₁ ∈ (W.p₁.dropUntil q₁ hq₁_p₁).support := hord₁.1 hq₁
  have ha₂_d₂ : a₂ ∈ (W.p₂.dropUntil q₂ hq₂_p₂).support := hord₂.1 hq₂
  have hq₁_nu₁ : q₁ ≠ W.u₁ := fun h => hq₁_nB.1 (h ▸ W.hu₁)
  have hq₂_nu₂ : q₂ ≠ W.u₂ := fun h => hq₂_nB.1 (h ▸ W.hu₂)
  have hq₁_nw₁ : q₁ ≠ W.w₁ := fun h => hq₁_nB.2 (h ▸ W.hw₁)
  have hq₂_nw₂ : q₂ ≠ W.w₂ := fun h => hq₂_nB.2 (h ▸ W.hw₂)
  have hu₁_nd₁ : W.u₁ ∉ (W.p₁.dropUntil q₁ hq₁_p₁).support := hord₁.2.2.1 hq₁_nu₁
  have hu₂_nd₂ : W.u₂ ∉ (W.p₂.dropUntil q₂ hq₂_p₂).support := hord₂.2.2.1 hq₂_nu₂
  have hw₁_nt₁ : W.w₁ ∉ (W.p₁.takeUntil q₁ hq₁_p₁).support := hord₁.2.2.2 hq₁_nw₁
  have hw₂_nt₂ : W.w₂ ∉ (W.p₂.takeUntil q₂ hq₂_p₂).support := hord₂.2.2.2 hq₂_nw₂
  have ha₁_nt₁ : a₁ ∉ (W.p₁.takeUntil q₁ hq₁_p₁).support := fun ha_t => by
    have hnd := W.hp₁.support_nodup
    rw [← Walk.take_spec W.p₁ hq₁_p₁, Walk.support_append, List.nodup_append] at hnd
    have htail : a₁ ∈ (W.p₁.dropUntil q₁ hq₁_p₁).support.tail := by
      cases hc : W.p₁.dropUntil q₁ hq₁_p₁ with
      | nil => simp [hc] at ha₁_d₁; exact (hq₁_na ha₁_d₁.symm).elim
      | cons _ _ =>
        rw [hc, Walk.support_cons, List.mem_cons] at ha₁_d₁
        exact ha₁_d₁.resolve_left hq₁_na.symm
    exact hnd.2.2 a₁ ha_t a₁ htail rfl
  have ha₂_nt₂ : a₂ ∉ (W.p₂.takeUntil q₂ hq₂_p₂).support := fun ha_t => by
    have hnd := W.hp₂.support_nodup
    rw [← Walk.take_spec W.p₂ hq₂_p₂, Walk.support_append, List.nodup_append] at hnd
    have htail : a₂ ∈ (W.p₂.dropUntil q₂ hq₂_p₂).support.tail := by
      cases hc : W.p₂.dropUntil q₂ hq₂_p₂ with
      | nil => simp [hc] at ha₂_d₂; exact (hq₂_na ha₂_d₂.symm).elim
      | cons _ _ =>
        rw [hc, Walk.support_cons, List.mem_cons] at ha₂_d₂
        exact ha₂_d₂.resolve_left hq₂_na.symm
    exact hnd.2.2 a₂ ha_t a₂ htail rfl
  have hq12 : q₁ ≠ q₂ := fun heq => by
    subst q₂
    rcases W.h12 q₁ hq₁_p₁ hq₂_p₂ with h | h
    · exact hq₁_nB.1 h
    · exact hq₁_nB.2 h
  let t₁ := W.p₁.takeUntil q₁ hq₁_p₁
  let t₂ := W.p₂.takeUntil q₂ hq₂_p₂
  let d₁ := W.p₁.dropUntil q₁ hq₁_p₁
  let d₂ := W.p₂.dropUntil q₂ hq₂_p₂
  let ear : G.Walk W.u₁ W.u₂ := (t₁.append Q).append t₂.reverse
  have ht1Q : (t₁.append Q).IsPath := isPath_append_of_inter (W.hp₁.takeUntil hq₁_p₁) hQ
    (fun x hx1 hx2 => by
      have hxp1 : x ∈ W.p₁.support := Walk.support_takeUntil_subset_support W.p₁ hq₁_p₁ hx1
      rcases hQ_int x hx2 (by simp [WMCore.coreSet, hxp1]) with hx_eq | hx_eq
      · exact hx_eq
      · subst x; rcases W.h12 q₂ hxp1 hq₂_p₂ with h | h; exact (hq₂_nB.1 h).elim; exact (hq₂_nB.2 h).elim)
  have hear_B₁ : ∀ x ∈ ear.support, x ∈ W.B₁ → x = W.u₁ ∨ x = W.u₂ := fun x hx hxB1 => by
    rcases (mem_support_append_iff _ _ x).1 hx with h1 | h2
    · rcases (mem_support_append_iff _ _ x).1 h1 with ht1 | hQx
      · exact Or.inl (W.hp₁_B₁ x (Walk.support_takeUntil_subset_support W.p₁ hq₁_p₁ (show _ ∈ (W.p₁.takeUntil q₁ hq₁_p₁).support from ht1)) hxB1)
      · rcases hQ_int x hQx (by simp [WMCore.coreSet, hxB1]) with hx_eq | hx_eq <;> subst x
        · exact (hq₁_nB.1 hxB1).elim
        · exact (hq₂_nB.1 hxB1).elim
    · have hxt2 : x ∈ t₂.support := by simpa [Walk.support_reverse] using h2
      exact Or.inr (W.hp₂_B₁ x (Walk.support_takeUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support from hxt2)) hxB1)
  have hear_nB₂ : ∀ x ∈ ear.support, x ∉ W.B₂ := fun x hx hxB2 => by
    rcases (mem_support_append_iff _ _ x).1 hx with h1 | h2
    · rcases (mem_support_append_iff _ _ x).1 h1 with ht1 | hQx
      · exact hw₁_nt₁ (mem_of_eq (W.hp₁_B₂ x (Walk.support_takeUntil_subset_support W.p₁ hq₁_p₁ (show _ ∈ (W.p₁.takeUntil q₁ hq₁_p₁).support from ht1)) hxB2) ht1)
      · rcases hQ_int x hQx (by simp [WMCore.coreSet, hxB2]) with hx_eq | hx_eq <;> subst x
        · exact hq₁_nB.2 hxB2
        · exact hq₂_nB.2 hxB2
    · have hxt2 : x ∈ t₂.support := by simpa [Walk.support_reverse] using h2
      exact hw₂_nt₂ (mem_of_eq (W.hp₂_B₂ x (Walk.support_takeUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support from hxt2)) hxB2) hxt2)
  have hQ_na₁ : a₁ ∉ Q.support := fun h => by
    rcases hQ_int a₁ h (by simp [WMCore.coreSet, W.ha₁]) with h1 | h2
    · exact hq₁_na h1.symm
    · rcases W.h12 a₁ W.ha₁ (h2 ▸ hq₂_p₂) with h' | h'
      · exact W.ha₁_out.1 h'
      · exact W.ha₁_out.2 h'
  have hQ_na₂ : a₂ ∉ Q.support := fun h => by
    rcases hQ_int a₂ h (by simp [WMCore.coreSet, W.ha₂]) with h1 | h2
    · rcases W.h12 a₂ (h1 ▸ hq₁_p₁) W.ha₂ with h' | h'
      · exact W.ha₂_out.1 h'
      · exact W.ha₂_out.2 h'
    · exact hq₂_na h2.symm
  have hQ_na₃ : a₃ ∉ Q.support := fun h => by
    rcases hQ_int a₃ h (by simp [WMCore.coreSet, W.ha₃]) with h1 | h2
    · rcases W.h13 a₃ (h1 ▸ hq₁_p₁) W.ha₃ with h' | h'
      · exact W.ha₃_out.1 h'
      · exact W.ha₃_out.2 h'
    · rcases W.h23 a₃ (h2 ▸ hq₂_p₂) W.ha₃ with h' | h'
      · exact W.ha₃_out.1 h'
      · exact W.ha₃_out.2 h'
  have hear_na₁ : a₁ ∉ ear.support := fun h => by
    rcases (mem_support_append_iff _ _ a₁).1 h with h1 | h2
    · rcases (mem_support_append_iff _ _ a₁).1 h1 with ht1 | hQx
      · exact ha₁_nt₁ ht1
      · exact hQ_na₁ hQx
    · have h' := Walk.support_takeUntil_subset_support _ _ (by simpa [Walk.support_reverse] using h2)
      rcases W.h12 a₁ W.ha₁ h' with hb | hb; exact W.ha₁_out.1 hb; exact W.ha₁_out.2 hb
  have hear_na₂ : a₂ ∉ ear.support := fun h => by
    rcases (mem_support_append_iff _ _ a₂).1 h with h1 | h2
    · rcases (mem_support_append_iff _ _ a₂).1 h1 with ht1 | hQx
      · have h' := Walk.support_takeUntil_subset_support _ _ ht1
        rcases W.h12 a₂ h' W.ha₂ with hb | hb; exact W.ha₂_out.1 hb; exact W.ha₂_out.2 hb
      · exact hQ_na₂ hQx
    · exact ha₂_nt₂ (by simpa [Walk.support_reverse] using h2)
  have hear_na₃ : a₃ ∉ ear.support := fun h => by
    rcases (mem_support_append_iff _ _ a₃).1 h with h1 | h2
    · rcases (mem_support_append_iff _ _ a₃).1 h1 with ht1 | hQx
      · have h' := Walk.support_takeUntil_subset_support _ _ ht1
        rcases W.h13 a₃ h' W.ha₃ with hb | hb; exact W.ha₃_out.1 hb; exact W.ha₃_out.2 hb
      · exact hQ_na₃ hQx
    · have h' := Walk.support_takeUntil_subset_support _ _ (by simpa [Walk.support_reverse] using h2)
      rcases W.h23 a₃ h' W.ha₃ with hb | hb; exact W.ha₃_out.1 hb; exact W.ha₃_out.2 hb
  have hq₁_ear : q₁ ∈ ear.support :=
    (mem_support_append_iff _ _ q₁).2 (Or.inl ((mem_support_append_iff _ _ q₁).2 (Or.inr (Walk.start_mem_support Q))))
  have hq₂_ear : q₂ ∈ ear.support :=
    (mem_support_append_iff _ _ q₂).2 (Or.inl ((mem_support_append_iff _ _ q₂).2 (Or.inr (Walk.end_mem_support Q))))
  let B₁' : Finset V := W.B₁ ∪ ear.support.toFinset
  have hd₁_B₁' : ∀ x ∈ d₁.support, x ∈ B₁' → x = q₁ := fun x hx hxB => by
    have hxp1 : x ∈ W.p₁.support := Walk.support_dropUntil_subset_support W.p₁ hq₁_p₁ (show _ ∈ (W.p₁.dropUntil q₁ hq₁_p₁).support from hx)
    rcases Finset.mem_union.1 hxB with hB1 | hE
    · exact (hu₁_nd₁ (mem_of_eq (W.hp₁_B₁ x hxp1 hB1) hx)).elim
    · have hE' := List.mem_toFinset.1 hE
      rcases (mem_support_append_iff _ _ x).1 hE' with h1 | h2
      · rcases (mem_support_append_iff _ _ x).1 h1 with ht1 | hQx
        · by_contra hxq
          have hnd := W.hp₁.support_nodup
          rw [← Walk.take_spec W.p₁ hq₁_p₁, Walk.support_append, List.nodup_append] at hnd
          have htail : x ∈ d₁.support.tail := by
            cases hc : d₁ with
            | nil => simp [hc] at hx; exact (hxq hx).elim
            | cons _ _ =>
              rw [hc, Walk.support_cons, List.mem_cons] at hx
              exact hx.resolve_left hxq
          exact hnd.2.2 x ht1 x htail rfl
        · rcases hQ_int x hQx (by simp [WMCore.coreSet, hxp1]) with hx_eq | hx_eq
          · exact hx_eq
          · subst x
            rcases W.h12 q₂ hxp1 hq₂_p₂ with h | h
            · exact (hq₂_nB.1 h).elim
            · exact (hq₂_nB.2 h).elim
      · have hxt2 : x ∈ t₂.support := by simpa [Walk.support_reverse] using h2
        have hxp2 : x ∈ W.p₂.support := Walk.support_takeUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support from hxt2)
        rcases W.h12 x hxp1 hxp2 with h | h
        · exact (hu₁_nd₁ (mem_of_eq (W.hp₁_B₁ x hxp1 h) hx)).elim
        · exact (hw₂_nt₂ (mem_of_eq (W.hp₂_B₂ x hxp2 h) hxt2)).elim
  have hd₂_B₁' : ∀ x ∈ d₂.support, x ∈ B₁' → x = q₂ := fun x hx hxB => by
    have hxp2 : x ∈ W.p₂.support := Walk.support_dropUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.dropUntil q₂ hq₂_p₂).support from hx)
    rcases Finset.mem_union.1 hxB with hB1 | hE
    · exact (hu₂_nd₂ (mem_of_eq (W.hp₂_B₁ x hxp2 hB1) hx)).elim
    · have hE' := List.mem_toFinset.1 hE
      rcases (mem_support_append_iff _ _ x).1 hE' with h1 | h2
      · rcases (mem_support_append_iff _ _ x).1 h1 with ht1 | hQx
        · have hxp1 : x ∈ W.p₁.support := Walk.support_takeUntil_subset_support W.p₁ hq₁_p₁ (show _ ∈ (W.p₁.takeUntil q₁ hq₁_p₁).support from ht1)
          rcases W.h12 x hxp1 hxp2 with h | h
          · exact (hu₂_nd₂ (mem_of_eq (W.hp₂_B₁ x hxp2 h) hx)).elim
          · exact (hw₁_nt₁ (mem_of_eq (W.hp₁_B₂ x hxp1 h) ht1)).elim
        · rcases hQ_int x hQx (by simp [WMCore.coreSet, hxp2]) with hx_eq | hx_eq
          · subst x
            rcases W.h12 q₁ hq₁_p₁ hxp2 with h | h
            · exact (hq₁_nB.1 h).elim
            · exact (hq₁_nB.2 h).elim
          · exact hx_eq
      · have hxt2 : x ∈ t₂.support := by simpa [Walk.support_reverse] using h2
        by_contra hxq
        have hnd := W.hp₂.support_nodup
        rw [← Walk.take_spec W.p₂ hq₂_p₂, Walk.support_append, List.nodup_append] at hnd
        have htail : x ∈ d₂.support.tail := by
          cases hc : d₂ with
          | nil => simp [hc] at hx; exact (hxq hx).elim
          | cons _ _ =>
            rw [hc, Walk.support_cons, List.mem_cons] at hx
            exact hx.resolve_left hxq
        exact hnd.2.2 x hxt2 x htail rfl
  have hp₃_B₁' : ∀ x ∈ W.p₃.support, x ∈ B₁' → x = W.u₃ := fun x hx hxB => by
    rcases Finset.mem_union.1 hxB with hB1 | hE
    · exact W.hp₃_B₁ x hx hB1
    · have hE' := List.mem_toFinset.1 hE
      rcases (mem_support_append_iff _ _ x).1 hE' with h1 | h2
      · rcases (mem_support_append_iff _ _ x).1 h1 with ht1 | hQx
        · have hxp1 : x ∈ W.p₁.support := Walk.support_takeUntil_subset_support W.p₁ hq₁_p₁ (show _ ∈ (W.p₁.takeUntil q₁ hq₁_p₁).support from ht1)
          rcases W.h13 x hxp1 hx with h | h
          · exact W.hp₃_B₁ x hx h
          · exact (hw₁_nt₁ (mem_of_eq (W.hp₁_B₂ x hxp1 h) ht1)).elim
        · rcases hQ_int x hQx (by simp [WMCore.coreSet, hx]) with hx_eq | hx_eq <;> subst x
          · rcases W.h13 q₁ hq₁_p₁ hx with h | h; exact (hq₁_nB.1 h).elim; exact (hq₁_nB.2 h).elim
          · rcases W.h23 q₂ hq₂_p₂ hx with h | h; exact (hq₂_nB.1 h).elim; exact (hq₂_nB.2 h).elim
      · have hxt2 : x ∈ t₂.support := by simpa [Walk.support_reverse] using h2
        have hxp2 : x ∈ W.p₂.support := Walk.support_takeUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support from hxt2)
        rcases W.h23 x hxp2 hx with h | h
        · exact W.hp₃_B₁ x hx h
        · exact (hw₂_nt₂ (mem_of_eq (W.hp₂_B₂ x hxp2 h) hxt2)).elim
  have hB₁'_2conn : IsTwoConnectedSet G B₁' := by
    have h12_inter : ∀ x ∈ (t₁.append Q).support, x ∈ t₂.reverse.support →
        x = W.u₁ ∨ x = W.u₂ ∨ x = q₂ := fun x hx1 hx2 => by
      have hxt2 : x ∈ t₂.support := by simpa [Walk.support_reverse] using hx2
      have hxp2 : x ∈ W.p₂.support := Walk.support_takeUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support from hxt2)
      rcases (mem_support_append_iff _ _ x).1 hx1 with h1 | h2
      · have hxp1 : x ∈ W.p₁.support := Walk.support_takeUntil_subset_support W.p₁ hq₁_p₁ h1
        rcases W.h12 x hxp1 hxp2 with hB1 | hB2
        · exact Or.inl (W.hp₁_B₁ x hxp1 hB1)
        · exact (hw₂_nt₂ (mem_of_eq (W.hp₂_B₂ x hxp2 hB2) hxt2)).elim
      · rcases hQ_int x h2 (by simp [WMCore.coreSet, hxp2]) with hx_eq | hx_eq
        · subst x
          rcases W.h12 q₁ hq₁_p₁ hxp2 with h | h; exact (hq₁_nB.1 h).elim; exact (hq₁_nB.2 h).elim
        · exact Or.inr (Or.inr hx_eq)
    rcases W.hB₁_shape with ⟨h1, hu12, _⟩ | ⟨h2, hu12, _, _⟩
    · -- `B₁ = {u₁}` and `u₁ = u₂`: `ear = (t₁.append Q).append t₂.reverse` is a cycle!
      have hlen : 3 ≤ (t₁.append Q).length + t₂.reverse.length := by
        have hl1 : 1 ≤ t₁.length := by
          by_contra h0
          exact hq₁_nu₁ (@Walk.eq_of_length_eq_zero _ _ _ _ t₁ (by omega)).symm
        have hl2 : 1 ≤ Q.length := by
          by_contra h0
          exact hq12 (@Walk.eq_of_length_eq_zero _ _ _ _ Q (by omega))
        have hl3 : 1 ≤ t₂.length := by
          by_contra h0
          exact hq₂_nu₂ (@Walk.eq_of_length_eq_zero _ _ _ _ t₂ (by omega)).symm
        simp only [Walk.length_append, Walk.length_reverse]; omega
      let t2r : G.Walk q₂ W.u₁ := t₂.reverse.copy rfl hu12.symm
      have ht2r_sup : ∀ x, x ∈ t2r.support ↔ x ∈ t₂.reverse.support := fun x => by
        simp [t2r]
      have ht2r_path : t2r.IsPath := by
        rw [Walk.isPath_def]; simpa [t2r] using ((W.hp₂.takeUntil hq₂_p₂).reverse).support_nodup
      have hcy : ((t₁.append Q).append t2r).IsCycle :=
        isCycle_append_of_inter ht1Q ht2r_path
          (fun h => hq₂_nu₂ (h.symm.trans hu12)) (by simpa [t2r] using hlen)
          (fun x hx1 hx2 => by
            rcases h12_inter x hx1 ((ht2r_sup x).1 hx2) with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inl hu12.symm
            · exact Or.inr rfl)
      have heq : B₁' = ((t₁.append Q).append t2r).support.toFinset := by
        ext x; simp only [B₁', Finset.mem_union, List.mem_toFinset]
        constructor
        · rintro (hx | h)
          · rcases Finset.card_eq_one.1 h1 with ⟨z, hz⟩
            have hzu : W.u₁ = z := by simpa [hz] using W.hu₁
            have hxz : x = z := by simpa [hz] using hx
            refine (mem_support_append_iff _ _ x).2 (Or.inl ((mem_support_append_iff _ _ x).2 (Or.inl ?_)))
            rw [hxz, ← hzu]; exact Walk.start_mem_support t₁
          · rw [mem_support_append_iff, ht2r_sup]
            exact (mem_support_append_iff _ _ x).1 h
        · intro h; right
          rw [mem_support_append_iff]
          rw [mem_support_append_iff, ht2r_sup] at h
          exact h
      rw [heq]; exact cycle_isTwoConnectedSet hcy
    · have hear_path : ear.IsPath := isPath_append_of_inter ht1Q (W.hp₂.takeUntil hq₂_p₂).reverse
        (fun x hx1 hx2 => by
          rcases h12_inter x hx1 hx2 with h1' | h2' | h3'
          · exfalso
            have hxt2 : x ∈ t₂.support := by simpa [Walk.support_reverse] using hx2
            have hxu2 := W.hp₂_B₁ x (Walk.support_takeUntil_subset_support W.p₂ hq₂_p₂ (show _ ∈ (W.p₂.takeUntil q₂ hq₂_p₂).support from hxt2)) (h1' ▸ W.hu₁)
            exact hu12 (h1'.symm.trans hxu2)
          · exfalso
            rcases (mem_support_append_iff _ _ x).1 hx1 with h1a | h1b
            · have hxu1 := W.hp₁_B₁ x (Walk.support_takeUntil_subset_support W.p₁ hq₁_p₁ h1a) (h2' ▸ W.hu₂)
              exact hu12 (hxu1.symm.trans h2')
            · rcases hQ_int x h1b (by simp [WMCore.coreSet, h2' ▸ W.hu₂]) with hx_eq | hx_eq
              · exact hq₁_nB.1 (hx_eq ▸ h2' ▸ W.hu₂)
              · exact hq₂_nB.1 (hx_eq ▸ h2' ▸ W.hu₂)
          · exact h3')
      exact ear_preserves_isTwoConnectedSet h2 W.hu₁ W.hu₂ hu12 ear hear_path hear_B₁
  refine ⟨{
    B₁ := B₁'
    B₂ := W.B₂
    u₁ := q₁, u₂ := q₂, u₃ := W.u₃
    w₁ := W.w₁, w₂ := W.w₂, w₃ := W.w₃
    p₁ := d₁, p₂ := d₂, p₃ := W.p₃
    hB₁_ne := ⟨q₁, Finset.mem_union_right _ (List.mem_toFinset.2 hq₁_ear)⟩
    hB₂_ne := W.hB₂_ne
    hB12 := Finset.disjoint_left.2 fun x hx1 hx2 => by
      rcases Finset.mem_union.1 hx1 with hB1 | hE
      · exact Finset.disjoint_left.1 W.hB12 hB1 hx2
      · exact hear_nB₂ x (List.mem_toFinset.1 hE) hx2
    hu₁ := Finset.mem_union_right _ (List.mem_toFinset.2 hq₁_ear)
    hu₂ := Finset.mem_union_right _ (List.mem_toFinset.2 hq₂_ear)
    hu₃ := Finset.mem_union_left _ W.hu₃
    hw₁ := W.hw₁, hw₂ := W.hw₂, hw₃ := W.hw₃
    hB₁_shape := Or.inr ⟨hB₁'_2conn, hq12,
      fun h => hq₁_nB.1 (h ▸ W.hu₃),
      fun h => hq₂_nB.1 (h ▸ W.hu₃)⟩
    hB₂_shape := W.hB₂_shape
    hp₁ := W.hp₁.dropUntil hq₁_p₁
    hp₂ := W.hp₂.dropUntil hq₂_p₂
    hp₃ := W.hp₃
    ha₁ := ha₁_d₁, ha₂ := ha₂_d₂, ha₃ := W.ha₃
    ha₁_out := ⟨fun h => (Finset.mem_union.1 h).elim W.ha₁_out.1 (fun he => hear_na₁ (List.mem_toFinset.1 he)), W.ha₁_out.2⟩
    ha₂_out := ⟨fun h => (Finset.mem_union.1 h).elim W.ha₂_out.1 (fun he => hear_na₂ (List.mem_toFinset.1 he)), W.ha₂_out.2⟩
    ha₃_out := ⟨fun h => (Finset.mem_union.1 h).elim W.ha₃_out.1 (fun he => hear_na₃ (List.mem_toFinset.1 he)), W.ha₃_out.2⟩
    hp₁_B₁ := hd₁_B₁'
    hp₁_B₂ := fun x hx => W.hp₁_B₂ x (Walk.support_dropUntil_subset_support _ _ hx)
    hp₂_B₁ := hd₂_B₁'
    hp₂_B₂ := fun x hx => W.hp₂_B₂ x (Walk.support_dropUntil_subset_support _ _ hx)
    hp₃_B₁ := hp₃_B₁'
    hp₃_B₂ := W.hp₃_B₂
    h12 := fun x hx1 hx2 => (W.h12 x (Walk.support_dropUntil_subset_support _ _ hx1)
      (Walk.support_dropUntil_subset_support _ _ hx2)).imp (Finset.mem_union_left _) id
    h13 := fun x hx1 hx3 => (W.h13 x (Walk.support_dropUntil_subset_support _ _ hx1) hx3).imp (Finset.mem_union_left _) id
    h23 := fun x hx2 hx3 => (W.h23 x (Walk.support_dropUntil_subset_support _ _ hx2) hx3).imp (Finset.mem_union_left _) id
  }, ?_⟩
  have hlt : W.B₁.card < B₁'.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left,
      fun heq => hq₁_nB.1 (heq ▸ Finset.mem_union_right _ (List.mem_toFinset.2 hq₁_ear))⟩)
  have h3 : 3 ≤ B₁'.card := hB₁'_2conn.1
  dsimp only [WMCore.metric]
  split_ifs <;> omega

/-- If `q ∈ p₁[a₁, w₁]` (outside `B₁ ∪ B₂`) is connected by a simple path `Q` internally disjoint
from `W.coreSet` to some `x ∈ B₁ \ {u₁}`, then `a₁, a₂, a₃` lie on a common cycle. -/
private lemma wmCore_cycle_of_back_chord [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ a₃ : V} (W : WMCore G a₁ a₂ a₃)
    {q x : V} (hq : q ∈ (W.p₁.dropUntil a₁ W.ha₁).support)
    (hq_nB : q ∉ W.B₁ ∧ q ∉ W.B₂) (hxB₁ : x ∈ W.B₁) (hx_nu₁ : x ≠ W.u₁)
    (Q : G.Walk q x) (hQ : Q.IsPath)
    (hQ_int : ∀ z ∈ Q.support, z ∈ W.coreSet → z = q ∨ z = x) :
    HasCycleThree G a₁ a₂ a₃ := by
  have hB₁_2c : IsTwoConnectedSet G W.B₁ ∧ W.u₁ ≠ W.u₂ ∧ W.u₁ ≠ W.u₃ ∧ W.u₂ ≠ W.u₃ := by
    rcases W.hB₁_shape with ⟨h1, _⟩ | h2
    · rcases Finset.card_eq_one.1 h1 with ⟨z, hz⟩
      exact (hx_nu₁ ((by simpa [hz] using hxB₁ : x = z).trans (by simpa [hz] using W.hu₁ : W.u₁ = z).symm)).elim
    · exact h2
  have hq_p₁ : q ∈ W.p₁.support := Walk.support_dropUntil_subset_support W.p₁ W.ha₁ hq
  have hord := takeUntil_dropUntil_order W.hp₁ W.ha₁ hq_p₁
  have ha₁_t : a₁ ∈ (W.p₁.takeUntil q hq_p₁).support := hord.2.1 hq
  have hw₁_nt : W.w₁ ∉ (W.p₁.takeUntil q hq_p₁).support := hord.2.2.2 (fun h => hq_nB.2 (h ▸ W.hw₁))
  have build : ∀ {b₂ b₃ : V} (W' : WMCore G a₁ b₂ b₃),
      q ∈ (W'.p₁.dropUntil a₁ W'.ha₁).support →
      ∀ (r₁ : G.Walk x W'.u₂) (r₂ : G.Walk W'.u₁ W'.u₃),
      r₁.IsPath → r₂.IsPath →
      (∀ z ∈ r₁.support, z ∈ W'.B₁) → (∀ z ∈ r₂.support, z ∈ W'.B₁) →
      (∀ z ∈ r₁.support, z ∉ r₂.support) →
      W'.B₁ = W.B₁ → W'.B₂ = W.B₂ → W'.u₁ = W.u₁ →
      W'.coreSet = W.coreSet →
      HasCycleThree G a₁ b₂ b₃ := by
    intro b₂ b₃ W' hq' r₁ r₂ hr₁ hr₂ hr₁S hr₂S hr12 hB1 hB2 hu1 hcS
    have hq'_p₁ : q ∈ W'.p₁.support := Walk.support_dropUntil_subset_support _ _ hq'
    have hord' := takeUntil_dropUntil_order W'.hp₁ W'.ha₁ hq'_p₁
    have ha₁_t' : a₁ ∈ (W'.p₁.takeUntil q hq'_p₁).support := hord'.2.1 hq'
    have hw₁_nt' : W'.w₁ ∉ (W'.p₁.takeUntil q hq'_p₁).support :=
      hord'.2.2.2 (fun h => hq_nB.2 (hB2 ▸ h ▸ W'.hw₁))
    have hq_nB' : q ∉ W'.B₁ ∧ q ∉ W'.B₂ := ⟨hB1 ▸ hq_nB.1, hB2 ▸ hq_nB.2⟩
    have hxB₁' : x ∈ W'.B₁ := hB1 ▸ hxB₁
    have hQ_int' : ∀ z ∈ Q.support, z ∈ W'.coreSet → z = q ∨ z = x := fun z hz hzc =>
      hQ_int z hz (hcS ▸ hzc)
    obtain ⟨rb, hrb, hrbS⟩ := W'.hasPathB₂ W'.hw₂ W'.hw₃
    let t := W'.p₁.takeUntil q hq'_p₁
    let seg1 : G.Walk W'.u₃ q := r₂.reverse.append t
    have hseg1 : seg1.IsPath := isPath_append_of_inter hr₂.reverse (W'.hp₁.takeUntil hq'_p₁)
      (fun z hz1 hz2 => W'.hp₁_B₁ z (Walk.support_takeUntil_subset_support _ _ hz2)
        (hr₂S z (by simpa [Walk.support_reverse] using hz1)))
    let seg2 : G.Walk q W'.u₂ := Q.append r₁
    have hseg2 : seg2.IsPath := isPath_append_of_inter hQ hr₁
      (fun z hz1 hz2 => by
        have hzc : z ∈ W'.coreSet := by simp [WMCore.coreSet, hr₁S z hz2]
        rcases hQ_int' z hz1 hzc with hz_e | hz_e <;> subst z
        · exact (hq_nB'.1 (hr₁S q hz2)).elim
        · rfl)
    let segA : G.Walk W'.u₃ W'.u₂ := seg1.append seg2
    have hsegA : segA.IsPath := isPath_append_of_inter hseg1 hseg2 (fun z hz1 hz2 => by
      rcases (mem_support_append_iff _ _ z).1 hz1 with h_r2 | h_t <;>
      rcases (mem_support_append_iff _ _ z).1 hz2 with h_Q | h_r1
      · rcases hQ_int' z h_Q (by simp [WMCore.coreSet, Finset.mem_coe.1 (hr₂S z (by simpa [Walk.support_reverse] using h_r2))]) with hz_e | hz_e <;> subst z
        · exact (hq_nB'.1 (hr₂S q (by simpa [Walk.support_reverse] using h_r2))).elim
        · exact (hr12 x (Walk.start_mem_support r₁) (by simpa [Walk.support_reverse] using h_r2)).elim
      · exact (hr12 z h_r1 (by simpa [Walk.support_reverse] using h_r2)).elim
      · rcases hQ_int' z h_Q (by simp [WMCore.coreSet, Walk.support_takeUntil_subset_support W'.p₁ hq'_p₁ (show _ ∈ (W'.p₁.takeUntil q hq'_p₁).support from h_t)]) with hz_e | hz_e <;> subst z
        · rfl
        · rcases W'.hB₁_shape with ⟨h1', _⟩ | ⟨_, _, _, _⟩
          · rcases Finset.card_eq_one.1 h1' with ⟨v, hv⟩
            have hxv : x = v := by simpa [hv, ← hB1] using hxB₁
            have huv : W.u₁ = v := by simpa [hv, ← hB1] using W.hu₁
            exact (hx_nu₁ (hxv.trans huv.symm)).elim
          · have hxp1 := Walk.support_takeUntil_subset_support W'.p₁ hq'_p₁ (show _ ∈ (W'.p₁.takeUntil q hq'_p₁).support from h_t)
            have hx_eq := W'.hp₁_B₁ x hxp1 hxB₁'
            exact (hx_nu₁ (hx_eq.trans hu1)).elim
      · have hzu1 := W'.hp₁_B₁ z (Walk.support_takeUntil_subset_support W'.p₁ hq'_p₁ (show _ ∈ (W'.p₁.takeUntil q hq'_p₁).support from h_t)) (hr₁S z h_r1)
        exact (hr12 z h_r1 (hzu1 ▸ Walk.start_mem_support r₂)).elim)
    let segB : G.Walk W'.u₂ W'.u₃ := (W'.p₂.append rb).append W'.p₃.reverse
    have hp2rb : (W'.p₂.append rb).IsPath := isPath_append_of_inter W'.hp₂ hrb
      (fun z hz1 hz2 => W'.hp₂_B₂ z hz1 (hrbS z hz2))
    have hsegB : segB.IsPath := isPath_append_of_inter hp2rb W'.hp₃.reverse
      (fun z hz1 hz2 => by
        have hzp3 : z ∈ W'.p₃.support := by simpa [Walk.support_reverse] using hz2
        rcases (mem_support_append_iff _ _ z).1 hz1 with h_p2 | h_rb
        · rcases W'.h23 z h_p2 hzp3 with h1 | h2
          · have hzu2 := W'.hp₂_B₁ z h_p2 h1
            have hzu3 := W'.hp₃_B₁ z hzp3 h1
            have hne23 : W'.u₂ ≠ W'.u₃ := by
              rcases W'.hB₁_shape with ⟨h1', _⟩ | ⟨_, _, _, h23⟩
              · rcases Finset.card_eq_one.1 h1' with ⟨v, hv⟩
                have hxv : x = v := by simpa [hv, ← hB1] using hxB₁
                have huv : W.u₁ = v := by simpa [hv, ← hB1] using W.hu₁
                exact (hx_nu₁ (hxv.trans huv.symm)).elim
              · exact h23
            exact (hne23 (hzu2.symm.trans hzu3)).elim
          · exact W'.hp₃_B₂ z hzp3 h2
        · exact W'.hp₃_B₂ z hzp3 (hrbS z h_rb))
    have hu32 : W'.u₃ ≠ W'.u₂ := by
      rcases W'.hB₁_shape with ⟨h1', _⟩ | ⟨_, _, _, h23⟩
      · rcases Finset.card_eq_one.1 h1' with ⟨v, hv⟩
        have hxv : x = v := by simpa [hv, ← hB1] using hxB₁
        have huv : W.u₁ = v := by simpa [hv, ← hB1] using W.hu₁
        exact (hx_nu₁ (hxv.trans huv.symm)).elim
      · exact h23.symm
    have hlen : 3 ≤ segA.length + segB.length := by
      have hQ1 : 1 ≤ Q.length := by
        by_contra h0; exact hq_nB'.1 ((@Walk.eq_of_length_eq_zero _ _ _ _ Q (by omega)) ▸ hxB₁')
      have hp21 : 1 ≤ W'.p₂.length := by
        by_contra h0
        exact Finset.disjoint_left.1 W'.hB12 W'.hu₂ ((@Walk.eq_of_length_eq_zero _ _ _ _ W'.p₂ (by omega)) ▸ W'.hw₂)
      have hp31 : 1 ≤ W'.p₃.length := by
        by_contra h0
        exact Finset.disjoint_left.1 W'.hB12 W'.hu₃ ((@Walk.eq_of_length_eq_zero _ _ _ _ W'.p₃ (by omega)) ▸ W'.hw₃)
      simp only [segA, segB, seg1, seg2, Walk.length_append, Walk.length_reverse]; omega
    have hcy : (segA.append segB).IsCycle := isCycle_append_of_inter hsegA hsegB hu32 hlen
      (fun z hzA hzB => by
        rcases (mem_support_append_iff _ _ z).1 hzA with h1 | h2 <;>
        rcases (mem_support_append_iff _ _ z).1 hzB with hb1 | h_p3
        · rcases (mem_support_append_iff _ _ z).1 h1 with h_r2 | h_t <;>
          rcases (mem_support_append_iff _ _ z).1 hb1 with h_p2 | h_rb
          · have hzB1 : z ∈ W'.B₁ := hr₂S z (by simpa [Walk.support_reverse] using h_r2)
            have hzu2 := W'.hp₂_B₁ z h_p2 hzB1
            exact (hr12 z (hzu2 ▸ Walk.end_mem_support r₁) (by simpa [Walk.support_reverse] using h_r2)).elim
          · exact (Finset.disjoint_left.1 W'.hB12 (hr₂S z (by simpa [Walk.support_reverse] using h_r2)) (hrbS z h_rb)).elim
          · rcases W'.h12 z (Walk.support_takeUntil_subset_support W'.p₁ hq'_p₁ (show _ ∈ (W'.p₁.takeUntil q hq'_p₁).support from h_t)) h_p2 with hB1' | hB2'
            · have hzu1 := W'.hp₁_B₁ z (Walk.support_takeUntil_subset_support W'.p₁ hq'_p₁ (show _ ∈ (W'.p₁.takeUntil q hq'_p₁).support from h_t)) hB1'
              exact (hr12 z ((W'.hp₂_B₁ z h_p2 hB1') ▸ Walk.end_mem_support r₁)
                (hzu1 ▸ Walk.start_mem_support r₂)).elim
            · exact (hw₁_nt' (mem_of_eq (W'.hp₁_B₂ z (Walk.support_takeUntil_subset_support W'.p₁ hq'_p₁ (show _ ∈ (W'.p₁.takeUntil q hq'_p₁).support from h_t)) hB2') h_t)).elim
          · exact (hw₁_nt' (mem_of_eq (W'.hp₁_B₂ z (Walk.support_takeUntil_subset_support W'.p₁ hq'_p₁ (show _ ∈ (W'.p₁.takeUntil q hq'_p₁).support from h_t)) (hrbS z h_rb)) h_t)).elim
        · have hzp3 : z ∈ W'.p₃.support := by simpa [Walk.support_reverse] using h_p3
          rcases (mem_support_append_iff _ _ z).1 h1 with h_r2 | h_t
          · exact Or.inl (W'.hp₃_B₁ z hzp3 (hr₂S z (by simpa [Walk.support_reverse] using h_r2)))
          · rcases W'.h13 z (Walk.support_takeUntil_subset_support W'.p₁ hq'_p₁ (show _ ∈ (W'.p₁.takeUntil q hq'_p₁).support from h_t)) hzp3 with hB1' | hB2'
            · rcases W'.hB₁_shape with ⟨h1', _⟩ | ⟨_, _, h13, _⟩
              · rcases Finset.card_eq_one.1 h1' with ⟨v, hv⟩
                have hxv : x = v := by simpa [hv, ← hB1] using hxB₁
                have huv : W.u₁ = v := by simpa [hv, ← hB1] using W.hu₁
                exact (hx_nu₁ (hxv.trans huv.symm)).elim
              · exact (h13 ((W'.hp₁_B₁ z (Walk.support_takeUntil_subset_support W'.p₁ hq'_p₁ (show _ ∈ (W'.p₁.takeUntil q hq'_p₁).support from h_t)) hB1').symm.trans
                  (W'.hp₃_B₁ z hzp3 hB1'))).elim
            · exact (hw₁_nt' (mem_of_eq (W'.hp₁_B₂ z (Walk.support_takeUntil_subset_support W'.p₁ hq'_p₁ (show _ ∈ (W'.p₁.takeUntil q hq'_p₁).support from h_t)) hB2') h_t)).elim
        · rcases (mem_support_append_iff _ _ z).1 h2 with h_Q | h_r1 <;>
          rcases (mem_support_append_iff _ _ z).1 hb1 with h_p2 | h_rb
          · rcases hQ_int' z h_Q (by simp [WMCore.coreSet, h_p2]) with hz_e | hz_e <;> subst z
            · rcases W'.h12 q hq'_p₁ h_p2 with h | h; exact (hq_nB'.1 h).elim; exact (hq_nB'.2 h).elim
            · exact Or.inr (W'.hp₂_B₁ x h_p2 hxB₁')
          · rcases hQ_int' z h_Q (by simp [WMCore.coreSet, Finset.mem_coe.1 (hrbS z h_rb)]) with hz_e | hz_e <;> subst z
            · exact (hq_nB'.2 (hrbS q h_rb)).elim
            · exact (Finset.disjoint_left.1 W'.hB12 hxB₁' (hrbS x h_rb)).elim
          · exact Or.inr (W'.hp₂_B₁ z h_p2 (hr₁S z h_r1))
          · exact (Finset.disjoint_left.1 W'.hB12 (hr₁S z h_r1) (hrbS z h_rb)).elim
        · have hzp3 : z ∈ W'.p₃.support := by simpa [Walk.support_reverse] using h_p3
          rcases (mem_support_append_iff _ _ z).1 h2 with h_Q | h_r1
          · rcases hQ_int' z h_Q (by simp [WMCore.coreSet, hzp3]) with hz_e | hz_e <;> subst z
            · rcases W'.h13 q hq'_p₁ hzp3 with h | h; exact (hq_nB'.1 h).elim; exact (hq_nB'.2 h).elim
            · have hxu3 := W'.hp₃_B₁ x hzp3 hxB₁'
              exact (hr12 x (Walk.start_mem_support r₁) (hxu3 ▸ Walk.end_mem_support r₂)).elim
          · have hzu3 := W'.hp₃_B₁ z hzp3 (hr₁S z h_r1)
            exact (hr12 z h_r1 (hzu3 ▸ Walk.end_mem_support r₂)).elim)
    refine ⟨W'.u₃, segA.append segB, hcy, ?_, ?_, ?_⟩
    · exact (mem_support_append_iff _ _ a₁).2 (Or.inl ((mem_support_append_iff _ _ a₁).2
        (Or.inl ((mem_support_append_iff _ _ a₁).2 (Or.inr ha₁_t')))))
    · exact (mem_support_append_iff _ _ b₂).2 (Or.inr ((mem_support_append_iff _ _ b₂).2
        (Or.inl ((mem_support_append_iff _ _ b₂).2 (Or.inl W'.ha₂)))))
    · exact (mem_support_append_iff _ _ b₃).2 (Or.inr ((mem_support_append_iff _ _ b₃).2
        (Or.inr (by simpa [Walk.support_reverse] using W'.ha₃))))
  rcases two_disjoint_paths_between_pairs hB₁_2c.1 hxB₁ W.hu₁ W.hu₂ W.hu₃ hx_nu₁ hB₁_2c.2.2.2 with
    ⟨r₁, r₂, hr₁, hr₂, hr₁S, hr₂S, hr12⟩ | ⟨r₁, r₂, hr₁, hr₂, hr₁S, hr₂S, hr12⟩
  · exact build W hq r₁ r₂ hr₁ hr₂ hr₁S hr₂S hr12 rfl rfl rfl rfl
  · exact (build W.perm23 hq r₁ r₂ hr₁ hr₂ hr₁S hr₂S hr12 rfl rfl rfl W.perm23_coreSet).perm23

/-- If `q ∈ p₁[u₁, a₁)` (outside `B₁ ∪ B₂`) connects by a simple path `Q` internally disjoint from
`W.coreSet` to some `x ∈ B₁ \ {u₁}`, we can strictly enlarge `W.metric`. -/
private lemma wmCore_grow_B1_of_single [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ a₃ : V} (W : WMCore G a₁ a₂ a₃)
    {q x : V} (hq : q ∈ (W.p₁.takeUntil a₁ W.ha₁).support) (hq_na : q ≠ a₁)
    (hq_nB : q ∉ W.B₁ ∧ q ∉ W.B₂) (hxB₁ : x ∈ W.B₁) (hx_nu₁ : x ≠ W.u₁)
    (Q : G.Walk q x) (hQ : Q.IsPath)
    (hQ_int : ∀ z ∈ Q.support, z ∈ W.coreSet → z = q ∨ z = x) :
    ∃ W' : WMCore G a₁ a₂ a₃, W.metric < W'.metric := by
  have hB₁_2c : IsTwoConnectedSet G W.B₁ ∧ W.u₁ ≠ W.u₂ ∧ W.u₁ ≠ W.u₃ ∧ W.u₂ ≠ W.u₃ := by
    rcases W.hB₁_shape with ⟨h1, _⟩ | h2
    · rcases Finset.card_eq_one.1 h1 with ⟨v, hv⟩
      exact (hx_nu₁ ((by simpa [hv] using hxB₁ : x = v).trans (by simpa [hv] using W.hu₁ : W.u₁ = v).symm)).elim
    · exact h2
  have hq_p₁ : q ∈ W.p₁.support := Walk.support_takeUntil_subset_support W.p₁ W.ha₁ hq
  have hord := takeUntil_dropUntil_order W.hp₁ W.ha₁ hq_p₁
  have ha₁_d : a₁ ∈ (W.p₁.dropUntil q hq_p₁).support := hord.1 hq
  have hq_nu₁ : q ≠ W.u₁ := fun h => hq_nB.1 (h ▸ W.hu₁)
  have hu₁_nd : W.u₁ ∉ (W.p₁.dropUntil q hq_p₁).support := hord.2.2.1 hq_nu₁
  have hw₁_nt : W.w₁ ∉ (W.p₁.takeUntil q hq_p₁).support := hord.2.2.2 (fun h => hq_nB.2 (h ▸ W.hw₁))
  have ha₁_nt : a₁ ∉ (W.p₁.takeUntil q hq_p₁).support := fun ha_t => by
    have hnd := W.hp₁.support_nodup
    rw [← Walk.take_spec W.p₁ hq_p₁, Walk.support_append, List.nodup_append] at hnd
    have htail : a₁ ∈ (W.p₁.dropUntil q hq_p₁).support.tail := by
      cases hc : W.p₁.dropUntil q hq_p₁ with
      | nil => simp [hc] at ha₁_d; exact (hq_na ha₁_d.symm).elim
      | cons _ _ =>
        rw [hc, Walk.support_cons, List.mem_cons] at ha₁_d
        exact ha₁_d.resolve_left hq_na.symm
    exact hnd.2.2 a₁ ha_t a₁ htail rfl
  let t₁ := W.p₁.takeUntil q hq_p₁
  let d₁ := W.p₁.dropUntil q hq_p₁
  let ear : G.Walk W.u₁ x := t₁.append Q
  have hear : ear.IsPath := isPath_append_of_inter (W.hp₁.takeUntil hq_p₁) hQ (fun z hz1 hz2 => by
    have hzp1 := Walk.support_takeUntil_subset_support _ _ hz1
    rcases hQ_int z hz2 (by simp [WMCore.coreSet, hzp1]) with hz_e | hz_e <;> subst z
    · rfl
    · exact (hx_nu₁ (W.hp₁_B₁ x hzp1 hxB₁)).elim)
  have hear_B₁ : ∀ z ∈ ear.support, z ∈ W.B₁ → z = W.u₁ ∨ z = x := fun z hz hzB => by
    rcases (mem_support_append_iff _ _ z).1 hz with h1 | h2
    · exact Or.inl (W.hp₁_B₁ z (Walk.support_takeUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.takeUntil q hq_p₁).support from h1)) hzB)
    · rcases hQ_int z h2 (by simp [WMCore.coreSet, hzB]) with hz_e | hz_e <;> subst z
      · exact (hq_nB.1 hzB).elim
      · exact Or.inr rfl
  have hB₁'_2c : IsTwoConnectedSet G (W.B₁ ∪ ear.support.toFinset) :=
    ear_preserves_isTwoConnectedSet hB₁_2c.1 W.hu₁ hxB₁ hx_nu₁.symm ear hear hear_B₁
  let B₁' : Finset V := W.B₁ ∪ ear.support.toFinset
  have hq_ear : q ∈ ear.support := (mem_support_append_iff _ _ q).2 (Or.inr (Walk.start_mem_support Q))
  have hear_nB₂ : ∀ z ∈ ear.support, z ∉ W.B₂ := fun z hz hzB => by
    rcases (mem_support_append_iff _ _ z).1 hz with h1 | h2
    · exact hw₁_nt (mem_of_eq (W.hp₁_B₂ z (Walk.support_takeUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.takeUntil q hq_p₁).support from h1)) hzB) h1)
    · rcases hQ_int z h2 (by simp [WMCore.coreSet, hzB]) with hz_e | hz_e <;> subst z
      · exact hq_nB.2 hzB
      · exact Finset.disjoint_left.1 W.hB12 hxB₁ hzB
  have hear_na₁ : a₁ ∉ ear.support := fun h => by
    rcases (mem_support_append_iff _ _ a₁).1 h with h1 | h2
    · exact ha₁_nt h1
    · rcases hQ_int a₁ h2 (by simp [WMCore.coreSet, W.ha₁]) with h' | h'
      · exact hq_na h'.symm
      · exact W.ha₁_out.1 (h' ▸ hxB₁)
  have hear_na₂ : a₂ ∉ ear.support := fun h => by
    rcases (mem_support_append_iff _ _ a₂).1 h with h1 | h2
    · rcases W.h12 a₂ (Walk.support_takeUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.takeUntil q hq_p₁).support from h1)) W.ha₂ with hb | hb
      · exact W.ha₂_out.1 hb
      · exact W.ha₂_out.2 hb
    · rcases hQ_int a₂ h2 (by simp [WMCore.coreSet, W.ha₂]) with h' | h'
      · rcases W.h12 a₂ (h' ▸ hq_p₁) W.ha₂ with hb | hb; exact W.ha₂_out.1 hb; exact W.ha₂_out.2 hb
      · exact W.ha₂_out.1 (h' ▸ hxB₁)
  have hear_na₃ : a₃ ∉ ear.support := fun h => by
    rcases (mem_support_append_iff _ _ a₃).1 h with h1 | h2
    · rcases W.h13 a₃ (Walk.support_takeUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.takeUntil q hq_p₁).support from h1)) W.ha₃ with hb | hb
      · exact W.ha₃_out.1 hb
      · exact W.ha₃_out.2 hb
    · rcases hQ_int a₃ h2 (by simp [WMCore.coreSet, W.ha₃]) with h' | h'
      · rcases W.h13 a₃ (h' ▸ hq_p₁) W.ha₃ with hb | hb; exact W.ha₃_out.1 hb; exact W.ha₃_out.2 hb
      · exact W.ha₃_out.1 (h' ▸ hxB₁)
  have hd₁_B₁' : ∀ z ∈ d₁.support, z ∈ B₁' → z = q := fun z hz hzB => by
    rcases Finset.mem_union.1 hzB with hB1 | hE
    · exact (hu₁_nd (mem_of_eq (W.hp₁_B₁ z (Walk.support_dropUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.dropUntil q hq_p₁).support from hz)) hB1) hz)).elim
    · rcases (mem_support_append_iff _ _ z).1 (List.mem_toFinset.1 hE) with h1 | h2
      · by_contra hzq
        have hnd := W.hp₁.support_nodup
        rw [← Walk.take_spec W.p₁ hq_p₁, Walk.support_append, List.nodup_append] at hnd
        have htail : z ∈ d₁.support.tail := by
          cases hc : d₁ with
          | nil => simp [hc] at hz; exact (hzq hz).elim
          | cons _ _ =>
            rw [hc, Walk.support_cons, List.mem_cons] at hz
            exact hz.resolve_left hzq
        exact hnd.2.2 z h1 z htail rfl
      · rcases hQ_int z h2 (by simp [WMCore.coreSet, Walk.support_dropUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.dropUntil q hq_p₁).support from hz)]) with hz_e | hz_e <;> subst z
        · rfl
        · exact (hu₁_nd (mem_of_eq (W.hp₁_B₁ x (Walk.support_dropUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.dropUntil q hq_p₁).support from hz)) hxB₁) hz)).elim
  have hp₂_B₁' : ∀ z ∈ W.p₂.support, z ∈ B₁' → z = W.u₂ := fun z hz hzB => by
    rcases Finset.mem_union.1 hzB with hB1 | hE
    · exact W.hp₂_B₁ z hz hB1
    · rcases (mem_support_append_iff _ _ z).1 (List.mem_toFinset.1 hE) with h1 | h2
      · rcases W.h12 z (Walk.support_takeUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.takeUntil q hq_p₁).support from h1)) hz with h | h
        · exact W.hp₂_B₁ z hz h
        · exact (hw₁_nt (mem_of_eq (W.hp₁_B₂ z (Walk.support_takeUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.takeUntil q hq_p₁).support from h1)) h) h1)).elim
      · rcases hQ_int z h2 (by simp [WMCore.coreSet, hz]) with hz_e | hz_e <;> subst z
        · rcases W.h12 q hq_p₁ hz with h | h; exact (hq_nB.1 h).elim; exact (hq_nB.2 h).elim
        · exact W.hp₂_B₁ x hz hxB₁
  have hp₃_B₁' : ∀ z ∈ W.p₃.support, z ∈ B₁' → z = W.u₃ := fun z hz hzB => by
    rcases Finset.mem_union.1 hzB with hB1 | hE
    · exact W.hp₃_B₁ z hz hB1
    · rcases (mem_support_append_iff _ _ z).1 (List.mem_toFinset.1 hE) with h1 | h2
      · rcases W.h13 z (Walk.support_takeUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.takeUntil q hq_p₁).support from h1)) hz with h | h
        · exact W.hp₃_B₁ z hz h
        · exact (hw₁_nt (mem_of_eq (W.hp₁_B₂ z (Walk.support_takeUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.takeUntil q hq_p₁).support from h1)) h) h1)).elim
      · rcases hQ_int z h2 (by simp [WMCore.coreSet, hz]) with hz_e | hz_e <;> subst z
        · rcases W.h13 q hq_p₁ hz with h | h; exact (hq_nB.1 h).elim; exact (hq_nB.2 h).elim
        · exact W.hp₃_B₁ x hz hxB₁
  refine ⟨{
    B₁ := B₁', B₂ := W.B₂
    u₁ := q, u₂ := W.u₂, u₃ := W.u₃
    w₁ := W.w₁, w₂ := W.w₂, w₃ := W.w₃
    p₁ := d₁, p₂ := W.p₂, p₃ := W.p₃
    hB₁_ne := ⟨q, Finset.mem_union_right _ (List.mem_toFinset.2 hq_ear)⟩
    hB₂_ne := W.hB₂_ne
    hB12 := Finset.disjoint_left.2 fun z hz1 hz2 => by
      rcases Finset.mem_union.1 hz1 with hB1 | hE
      · exact Finset.disjoint_left.1 W.hB12 hB1 hz2
      · exact hear_nB₂ z (List.mem_toFinset.1 hE) hz2
    hu₁ := Finset.mem_union_right _ (List.mem_toFinset.2 hq_ear)
    hu₂ := Finset.mem_union_left _ W.hu₂
    hu₃ := Finset.mem_union_left _ W.hu₃
    hw₁ := W.hw₁, hw₂ := W.hw₂, hw₃ := W.hw₃
    hB₁_shape := Or.inr ⟨hB₁'_2c,
      fun h => hq_nB.1 (h ▸ W.hu₂),
      fun h => hq_nB.1 (h ▸ W.hu₃),
      hB₁_2c.2.2.2⟩
    hB₂_shape := W.hB₂_shape
    hp₁ := W.hp₁.dropUntil hq_p₁
    hp₂ := W.hp₂, hp₃ := W.hp₃
    ha₁ := ha₁_d, ha₂ := W.ha₂, ha₃ := W.ha₃
    ha₁_out := ⟨fun h => (Finset.mem_union.1 h).elim W.ha₁_out.1 (fun he => hear_na₁ (List.mem_toFinset.1 he)), W.ha₁_out.2⟩
    ha₂_out := ⟨fun h => (Finset.mem_union.1 h).elim W.ha₂_out.1 (fun he => hear_na₂ (List.mem_toFinset.1 he)), W.ha₂_out.2⟩
    ha₃_out := ⟨fun h => (Finset.mem_union.1 h).elim W.ha₃_out.1 (fun he => hear_na₃ (List.mem_toFinset.1 he)), W.ha₃_out.2⟩
    hp₁_B₁ := hd₁_B₁'
    hp₁_B₂ := fun z hz => W.hp₁_B₂ z (Walk.support_dropUntil_subset_support W.p₁ hq_p₁ (show _ ∈ (W.p₁.dropUntil q hq_p₁).support from hz))
    hp₂_B₁ := hp₂_B₁', hp₂_B₂ := W.hp₂_B₂
    hp₃_B₁ := hp₃_B₁', hp₃_B₂ := W.hp₃_B₂
    h12 := fun z hz1 hz2 => (W.h12 z (Walk.support_dropUntil_subset_support W.p₁ hq_p₁ hz1) hz2).imp (Finset.mem_union_left _) id
    h13 := fun z hz1 hz3 => (W.h13 z (Walk.support_dropUntil_subset_support W.p₁ hq_p₁ hz1) hz3).imp (Finset.mem_union_left _) id
    h23 := fun z hz2 hz3 => (W.h23 z hz2 hz3).imp (Finset.mem_union_left _) id
  }, ?_⟩
  have hlt : W.B₁.card < B₁'.card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left,
      fun heq => hq_nB.1 (heq ▸ Finset.mem_union_right _ (List.mem_toFinset.2 hq_ear))⟩)
  have h3 : 3 ≤ B₁'.card := hB₁'_2c.1
  dsimp only [WMCore.metric]
  split_ifs <;> omega

/-- When `3 ≤ B₁.card ∧ 3 ≤ B₂.card`, any simple path `Q : x → y` from `x ∈ B₁` to `y ∈ B₂`
internally disjoint from `W.coreSet` with `(x, y) ∉ {(u₁, w₁), (u₂, w₂), (u₃, w₃)}` produces a
cycle through `a₁, a₂, a₃`. -/
private lemma wmCore_cycle_of_B1_B2_path [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ a₃ : V} (W : WMCore G a₁ a₂ a₃)
    (hB₁_3 : 3 ≤ W.B₁.card) (hB₂_3 : 3 ≤ W.B₂.card)
    {x y : V} (hx : x ∈ W.B₁) (hy : y ∈ W.B₂)
    (hnot : ¬ ((x = W.u₁ ∧ y = W.w₁) ∨ (x = W.u₂ ∧ y = W.w₂) ∨ (x = W.u₃ ∧ y = W.w₃)))
    (Q : G.Walk x y) (hQ : Q.IsPath)
    (hQ_int : ∀ z ∈ Q.support, z ∈ W.coreSet → z = x ∨ z = y) :
    HasCycleThree G a₁ a₂ a₃ := by
  have hB₁_2c : IsTwoConnectedSet G W.B₁ ∧ W.u₁ ≠ W.u₂ ∧ W.u₁ ≠ W.u₃ ∧ W.u₂ ≠ W.u₃ := by
    rcases W.hB₁_shape with ⟨h1, _⟩ | h2; omega; exact h2
  have hB₂_2c : IsTwoConnectedSet G W.B₂ ∧ W.w₁ ≠ W.w₂ ∧ W.w₁ ≠ W.w₃ ∧ W.w₂ ≠ W.w₃ := by
    rcases W.hB₂_shape with ⟨h1, _⟩ | h2; omega; exact h2
  -- Core builder given `x ≠ u₁` and `y ≠ w₂ ∧ y ≠ w₃` (or `y` matching neither of the remaining pair).
  have core : ∀ {b₁ b₂ b₃ : V} (W' : WMCore G b₁ b₂ b₃),
      W'.B₁ = W.B₁ → W'.B₂ = W.B₂ → W'.coreSet = W.coreSet →
      x ≠ W'.u₁ → y ≠ W'.w₂ → y ≠ W'.w₃ →
      HasCycleThree G b₁ b₂ b₃ := by
    intro b₁ b₂ b₃ W' hB1 hB2 hcS hxu1 hyw2 hyw3
    have hx' : x ∈ W'.B₁ := hB1 ▸ hx
    have hy' : y ∈ W'.B₂ := hB2 ▸ hy
    have hQ' : ∀ z ∈ Q.support, z ∈ W'.coreSet → z = x ∨ z = y := fun z hz hzc => hQ_int z hz (hcS ▸ hzc)
    have h1 : IsTwoConnectedSet G W'.B₁ ∧ W'.u₁ ≠ W'.u₂ ∧ W'.u₁ ≠ W'.u₃ ∧ W'.u₂ ≠ W'.u₃ := by
      rcases W'.hB₁_shape with ⟨hc, _⟩ | h2; rw [hB1] at hc; omega; exact h2
    have h2 : IsTwoConnectedSet G W'.B₂ ∧ W'.w₁ ≠ W'.w₂ ∧ W'.w₁ ≠ W'.w₃ ∧ W'.w₂ ≠ W'.w₃ := by
      rcases W'.hB₂_shape with ⟨hc, _⟩ | h2; rw [hB2] at hc; omega; exact h2
    have finish : ∀ {c₁ c₂ c₃ : V} (W'' : WMCore G c₁ c₂ c₃),
        W''.B₁ = W'.B₁ → W''.B₂ = W'.B₂ → W''.coreSet = W'.coreSet →
        ∀ (α₁ : G.Walk x W''.u₂) (α₂ : G.Walk W''.u₁ W''.u₃),
        α₁.IsPath → α₂.IsPath →
        (∀ z ∈ α₁.support, z ∈ W''.B₁) → (∀ z ∈ α₂.support, z ∈ W''.B₁) →
        (∀ z ∈ α₁.support, z ∉ α₂.support) →
        y ≠ W''.w₂ →
        HasCycleThree G c₁ c₂ c₃ := by
      intro c₁ c₂ c₃ W'' hB1' hB2' hcS' α₁ α₂ hα₁ hα₂ hα₁S hα₂S hα12 hyw2'
      have hx'' : x ∈ W''.B₁ := hB1' ▸ hx'
      have hy'' : y ∈ W''.B₂ := hB2' ▸ hy'
      have hQ'' : ∀ z ∈ Q.support, z ∈ W''.coreSet → z = x ∨ z = y := fun z hz hzc => hQ' z hz (hcS' ▸ hzc)
      have h2'' : IsTwoConnectedSet G W''.B₂ ∧ W''.w₁ ≠ W''.w₂ ∧ W''.w₁ ≠ W''.w₃ ∧ W''.w₂ ≠ W''.w₃ := by
        rcases W''.hB₂_shape with ⟨hc, _⟩ | h2; rw [hB2', hB2] at hc; omega; exact h2
      have h1'' : W''.u₁ ≠ W''.u₂ ∧ W''.u₁ ≠ W''.u₃ ∧ W''.u₂ ≠ W''.u₃ := by
        rcases W''.hB₁_shape with ⟨hc, _⟩ | ⟨_, h12, h13, h23⟩
        · rw [hB1', hB1] at hc; omega
        · exact ⟨h12, h13, h23⟩
      -- Helper to glue `β₁ : y → W''.w₁` and `β₂ : W''.w₂ → W''.w₃` (or swapped endpoints `(w₃, w₁)`)
      have glue : ∀ (β₁ : G.Walk y W''.w₁) (β₂ : G.Walk W''.w₂ W''.w₃),
          β₁.IsPath → β₂.IsPath →
          (∀ z ∈ β₁.support, z ∈ W''.B₂) → (∀ z ∈ β₂.support, z ∈ W''.B₂) →
          (∀ z ∈ β₁.support, z ∉ β₂.support) →
          HasCycleThree G c₁ c₂ c₃ := by
        intro β₁ β₂ hβ₁ hβ₂ hβ₁S hβ₂S hβ12
        -- Cycle: x -[Q]-> y -[β₁]-> w₁ -[p₁.rev]-> u₁ -[α₂]-> u₃ -[p₃]-> w₃ -[β₂.rev]-> w₂ -[p₂.rev]-> u₂ -[α₁.rev]-> x
        let A1 : G.Walk x W''.w₁ := Q.append β₁
        have hA1 : A1.IsPath := isPath_append_of_inter hQ hβ₁ (fun z hz1 hz2 => by
          rcases hQ'' z hz1 (by simp [WMCore.coreSet, Finset.mem_coe.1 (hβ₁S z hz2)]) with hz_e | hz_e <;> subst z
          · exact (Finset.disjoint_left.1 W''.hB12 hx'' (hβ₁S x hz2)).elim
          · rfl)
        let A2 : G.Walk W''.w₁ W''.u₃ := W''.p₁.reverse.append α₂
        have hA2 : A2.IsPath := isPath_append_of_inter W''.hp₁.reverse hα₂ (fun z hz1 hz2 =>
          W''.hp₁_B₁ z (by simpa [Walk.support_reverse] using hz1) (hα₂S z hz2))
        let A : G.Walk x W''.u₃ := A1.append A2
        have hA : A.IsPath := isPath_append_of_inter hA1 hA2 (fun z hz1 hz2 => by
          rcases (mem_support_append_iff _ _ z).1 hz1 with h_Q | h_b1 <;>
          rcases (mem_support_append_iff _ _ z).1 hz2 with h_p1 | h_a2
          · have hzp1 : z ∈ W''.p₁.support := by simpa [Walk.support_reverse] using h_p1
            rcases hQ'' z h_Q (by simp [WMCore.coreSet, hzp1]) with hz_e | hz_e <;> subst z
            · exact (hα12 x (Walk.start_mem_support α₁) (W''.hp₁_B₁ x hzp1 hx'' ▸ Walk.start_mem_support α₂)).elim
            · exact W''.hp₁_B₂ y hzp1 hy''
          · rcases hQ'' z h_Q (by simp [WMCore.coreSet, Finset.mem_coe.1 (hα₂S z h_a2)]) with hz_e | hz_e <;> subst z
            · exact (hα12 x (Walk.start_mem_support α₁) h_a2).elim
            · exact (Finset.disjoint_left.1 W''.hB12 (hα₂S y h_a2) hy'').elim
          · exact W''.hp₁_B₂ z (by simpa [Walk.support_reverse] using h_p1) (hβ₁S z h_b1)
          · exact (Finset.disjoint_left.1 W''.hB12 (hα₂S z h_a2) (hβ₁S z h_b1)).elim)
        let B1 : G.Walk W''.u₃ W''.w₂ := W''.p₃.append β₂.reverse
        have hB1p : B1.IsPath := isPath_append_of_inter W''.hp₃ hβ₂.reverse (fun z hz1 hz2 =>
          W''.hp₃_B₂ z hz1 (hβ₂S z (by simpa [Walk.support_reverse] using hz2)))
        let B2 : G.Walk W''.w₂ x := W''.p₂.reverse.append α₁.reverse
        have hB2p : B2.IsPath := isPath_append_of_inter W''.hp₂.reverse hα₁.reverse (fun z hz1 hz2 =>
          W''.hp₂_B₁ z (by simpa [Walk.support_reverse] using hz1)
            (hα₁S z (by simpa [Walk.support_reverse] using hz2)))
        let B : G.Walk W''.u₃ x := B1.append B2
        have hBp : B.IsPath := isPath_append_of_inter hB1p hB2p (fun z hz1 hz2 => by
          rcases (mem_support_append_iff _ _ z).1 hz1 with h_p3 | h_b2 <;>
          rcases (mem_support_append_iff _ _ z).1 hz2 with h_p2 | h_a1
          · have hzp2 : z ∈ W''.p₂.support := by simpa [Walk.support_reverse] using h_p2
            rcases W''.h23 z hzp2 h_p3 with hB1 | hB2
            · exact (h1''.2.2 (W''.hp₂_B₁ z hzp2 hB1 |>.symm.trans (W''.hp₃_B₁ z h_p3 hB1))).elim
            · exact W''.hp₂_B₂ z hzp2 hB2
          · exact (hα12 z (by simpa [Walk.support_reverse] using h_a1)
              (W''.hp₃_B₁ z h_p3 (hα₁S z (by simpa [Walk.support_reverse] using h_a1)) ▸ Walk.end_mem_support α₂)).elim
          · exact W''.hp₂_B₂ z (by simpa [Walk.support_reverse] using h_p2) (hβ₂S z (by simpa [Walk.support_reverse] using h_b2))
          · exact (Finset.disjoint_left.1 W''.hB12 (hα₁S z (by simpa [Walk.support_reverse] using h_a1))
              (hβ₂S z (by simpa [Walk.support_reverse] using h_b2))).elim)
        have hxu3 : x ≠ W''.u₃ := fun heq => hα12 x (Walk.start_mem_support α₁) (heq ▸ Walk.end_mem_support α₂)
        have hlen : 3 ≤ A.length + B.length := by
          have hp1l : 1 ≤ W''.p₁.length := by
            by_contra h0; exact Finset.disjoint_left.1 W''.hB12 W''.hu₁ ((@Walk.eq_of_length_eq_zero _ _ _ _ W''.p₁ (by omega)) ▸ W''.hw₁)
          have hp2l : 1 ≤ W''.p₂.length := by
            by_contra h0; exact Finset.disjoint_left.1 W''.hB12 W''.hu₂ ((@Walk.eq_of_length_eq_zero _ _ _ _ W''.p₂ (by omega)) ▸ W''.hw₂)
          have hp3l : 1 ≤ W''.p₃.length := by
            by_contra h0; exact Finset.disjoint_left.1 W''.hB12 W''.hu₃ ((@Walk.eq_of_length_eq_zero _ _ _ _ W''.p₃ (by omega)) ▸ W''.hw₃)
          simp only [A, B, A1, A2, B1, B2, Walk.length_append, Walk.length_reverse]; omega
        have hcy : (A.append B).IsCycle := isCycle_append_of_inter hA hBp hxu3 hlen (fun z hzA hzB => by
          rcases (mem_support_append_iff _ _ z).1 hzA with ha1 | ha2 <;>
          rcases (mem_support_append_iff _ _ z).1 hzB with hb1 | hb2
          · rcases (mem_support_append_iff _ _ z).1 ha1 with h_Q | h_b1 <;>
            rcases (mem_support_append_iff _ _ z).1 hb1 with h_p3 | h_b2
            · rcases hQ'' z h_Q (by simp [WMCore.coreSet, h_p3]) with hz_e | hz_e <;> subst z
              · exact (hα12 x (Walk.start_mem_support α₁) (W''.hp₃_B₁ x h_p3 hx'' ▸ Walk.end_mem_support α₂)).elim
              · exact (hβ12 y (Walk.start_mem_support β₁) (W''.hp₃_B₂ y h_p3 hy'' ▸ Walk.end_mem_support β₂)).elim
            · rcases hQ'' z h_Q (by simp [WMCore.coreSet, Finset.mem_coe.1 (hβ₂S z (by simpa [Walk.support_reverse] using h_b2))]) with hz_e | hz_e <;> subst z
              · exact (Finset.disjoint_left.1 W''.hB12 hx'' (hβ₂S x (by simpa [Walk.support_reverse] using h_b2))).elim
              · exact (hβ12 y (Walk.start_mem_support β₁) (by simpa [Walk.support_reverse] using h_b2)).elim
            · exact (hβ12 z h_b1 (W''.hp₃_B₂ z h_p3 (hβ₁S z h_b1) ▸ Walk.end_mem_support β₂)).elim
            · exact (hβ12 z h_b1 (by simpa [Walk.support_reverse] using h_b2)).elim
          · rcases (mem_support_append_iff _ _ z).1 ha1 with h_Q | h_b1 <;>
            rcases (mem_support_append_iff _ _ z).1 hb2 with h_p2 | h_a1
            · rcases hQ'' z h_Q (by simp [WMCore.coreSet, show z ∈ W''.p₂.support by simpa [Walk.support_reverse] using h_p2]) with hz_e | hz_e <;> subst z
              · exact Or.inl rfl
              · exact (hβ12 y (Walk.start_mem_support β₁)
                  (W''.hp₂_B₂ y (by simpa [Walk.support_reverse] using h_p2) hy'' ▸ Walk.start_mem_support β₂)).elim
            · rcases hQ'' z h_Q (by simp [WMCore.coreSet, Finset.mem_coe.1 (hα₁S z (by simpa [Walk.support_reverse] using h_a1))]) with hz_e | hz_e <;> subst z
              · exact Or.inl rfl
              · exact (Finset.disjoint_left.1 W''.hB12 (hα₁S y (by simpa [Walk.support_reverse] using h_a1)) hy'').elim
            · exact (hβ12 z h_b1 (W''.hp₂_B₂ z (by simpa [Walk.support_reverse] using h_p2) (hβ₁S z h_b1) ▸ Walk.start_mem_support β₂)).elim
            · exact (Finset.disjoint_left.1 W''.hB12 (hα₁S z (by simpa [Walk.support_reverse] using h_a1)) (hβ₁S z h_b1)).elim
          · rcases (mem_support_append_iff _ _ z).1 ha2 with h_p1 | h_a2 <;>
            rcases (mem_support_append_iff _ _ z).1 hb1 with h_p3 | h_b2
            · have hzp1 : z ∈ W''.p₁.support := by simpa [Walk.support_reverse] using h_p1
              rcases W''.h13 z hzp1 h_p3 with hB1' | hB2'
              · exact (h1''.2.1 ((W''.hp₁_B₁ z hzp1 hB1').symm.trans (W''.hp₃_B₁ z h_p3 hB1'))).elim
              · exact (h2''.2.2.1 ((W''.hp₁_B₂ z hzp1 hB2').symm.trans (W''.hp₃_B₂ z h_p3 hB2'))).elim
            · exact (hβ12 z (W''.hp₁_B₂ z (by simpa [Walk.support_reverse] using h_p1)
                (hβ₂S z (by simpa [Walk.support_reverse] using h_b2)) ▸ Walk.end_mem_support β₁)
                (by simpa [Walk.support_reverse] using h_b2)).elim
            · exact Or.inr (W''.hp₃_B₁ z h_p3 (hα₂S z h_a2))
            · exact (Finset.disjoint_left.1 W''.hB12 (hα₂S z h_a2) (hβ₂S z (by simpa [Walk.support_reverse] using h_b2))).elim
          · rcases (mem_support_append_iff _ _ z).1 ha2 with h_p1 | h_a2 <;>
            rcases (mem_support_append_iff _ _ z).1 hb2 with h_p2 | h_a1
            · have hzp1 : z ∈ W''.p₁.support := by simpa [Walk.support_reverse] using h_p1
              have hzp2 : z ∈ W''.p₂.support := by simpa [Walk.support_reverse] using h_p2
              rcases W''.h12 z hzp1 hzp2 with hB1' | hB2'
              · exact (h1''.1 ((W''.hp₁_B₁ z hzp1 hB1').symm.trans (W''.hp₂_B₁ z hzp2 hB1'))).elim
              · exact (h2''.2.1 ((W''.hp₁_B₂ z hzp1 hB2').symm.trans (W''.hp₂_B₂ z hzp2 hB2'))).elim
            · exact (hα12 z (by simpa [Walk.support_reverse] using h_a1)
                (W''.hp₁_B₁ z (by simpa [Walk.support_reverse] using h_p1)
                  (hα₁S z (by simpa [Walk.support_reverse] using h_a1)) ▸ Walk.start_mem_support α₂)).elim
            · exact (hα12 z (W''.hp₂_B₁ z (by simpa [Walk.support_reverse] using h_p2) (hα₂S z h_a2) ▸ Walk.end_mem_support α₁) h_a2).elim
            · exact (hα12 z (by simpa [Walk.support_reverse] using h_a1) h_a2).elim)
        refine ⟨x, A.append B, hcy, ?_, ?_, ?_⟩
        · exact (mem_support_append_iff _ _ c₁).2 (Or.inl ((mem_support_append_iff _ _ c₁).2
            (Or.inr ((mem_support_append_iff _ _ c₁).2 (Or.inl (by simpa [Walk.support_reverse] using W''.ha₁))))))
        · exact (mem_support_append_iff _ _ c₂).2 (Or.inr ((mem_support_append_iff _ _ c₂).2
            (Or.inr ((mem_support_append_iff _ _ c₂).2 (Or.inl (by simpa [Walk.support_reverse] using W''.ha₂))))))
        · exact (mem_support_append_iff _ _ c₃).2 (Or.inr ((mem_support_append_iff _ _ c₃).2
            (Or.inl ((mem_support_append_iff _ _ c₃).2 (Or.inl W''.ha₃)))))
      rcases two_disjoint_paths_between_pairs h2''.1 hy'' W''.hw₂ W''.hw₁ W''.hw₃ hyw2' h2''.2.2.1 with
        ⟨β₁, β₂, hβ₁, hβ₂, hβ₁S, hβ₂S, hβ12⟩ | ⟨β₁', β₂', hβ₁', hβ₂', hβ₁'S, hβ₂'S, hβ12'⟩
      · exact glue β₁ β₂ hβ₁ hβ₂ hβ₁S hβ₂S hβ12
      · -- Other pairing in `B₂`: `β₁' : y → w₃`, `β₂' : w₂ → w₁`.
        -- Trace: x -[Q]-> y -[β₁']-> w₃ -[p₃.rev]-> u₃ -[α₂.rev]-> u₁ -[p₁]-> w₁ -[β₂'.rev]-> w₂ -[p₂.rev]-> u₂ -[α₁.rev]-> x
        let A : G.Walk x W''.u₁ := (Q.append β₁').append (W''.p₃.reverse.append α₂.reverse)
        let B : G.Walk W''.u₁ x := (W''.p₁.append β₂'.reverse).append (W''.p₂.reverse.append α₁.reverse)
        have hA1 : (Q.append β₁').IsPath := isPath_append_of_inter hQ hβ₁' (fun z hz1 hz2 => by
          rcases hQ'' z hz1 (by simp [WMCore.coreSet, Finset.mem_coe.1 (hβ₁'S z hz2)]) with hz_e | hz_e <;> subst z
          · exact (Finset.disjoint_left.1 W''.hB12 hx'' (hβ₁'S x hz2)).elim
          · rfl)
        have hA2 : (W''.p₃.reverse.append α₂.reverse).IsPath := isPath_append_of_inter W''.hp₃.reverse hα₂.reverse
          (fun z hz1 hz2 => W''.hp₃_B₁ z (by simpa [Walk.support_reverse] using hz1)
            (hα₂S z (by simpa [Walk.support_reverse] using hz2)))
        have hA : A.IsPath := isPath_append_of_inter hA1 hA2 (fun z hz1 hz2 => by
          rcases (mem_support_append_iff _ _ z).1 hz1 with h_Q | h_b1 <;>
          rcases (mem_support_append_iff _ _ z).1 hz2 with h_p3 | h_a2
          · rcases hQ'' z h_Q (by simp [WMCore.coreSet, show z ∈ W''.p₃.support by simpa [Walk.support_reverse] using h_p3]) with hz_e | hz_e <;> subst z
            · exact (hα12 x (Walk.start_mem_support α₁)
                (W''.hp₃_B₁ x (by simpa [Walk.support_reverse] using h_p3) hx'' ▸ Walk.end_mem_support α₂)).elim
            · exact W''.hp₃_B₂ y (by simpa [Walk.support_reverse] using h_p3) hy''
          · rcases hQ'' z h_Q (by simp [WMCore.coreSet, Finset.mem_coe.1 (hα₂S z (by simpa [Walk.support_reverse] using h_a2))]) with hz_e | hz_e <;> subst z
            · exact (hα12 x (Walk.start_mem_support α₁) (by simpa [Walk.support_reverse] using h_a2)).elim
            · exact (Finset.disjoint_left.1 W''.hB12 (hα₂S y (by simpa [Walk.support_reverse] using h_a2)) hy'').elim
          · exact W''.hp₃_B₂ z (by simpa [Walk.support_reverse] using h_p3) (hβ₁'S z h_b1)
          · exact (Finset.disjoint_left.1 W''.hB12 (hα₂S z (by simpa [Walk.support_reverse] using h_a2)) (hβ₁'S z h_b1)).elim)
        have hB1p : (W''.p₁.append β₂'.reverse).IsPath := isPath_append_of_inter W''.hp₁ hβ₂'.reverse
          (fun z hz1 hz2 => W''.hp₁_B₂ z hz1 (hβ₂'S z (by simpa [Walk.support_reverse] using hz2)))
        have hB2p : (W''.p₂.reverse.append α₁.reverse).IsPath := isPath_append_of_inter W''.hp₂.reverse hα₁.reverse
          (fun z hz1 hz2 => W''.hp₂_B₁ z (by simpa [Walk.support_reverse] using hz1)
            (hα₁S z (by simpa [Walk.support_reverse] using hz2)))
        have hBp : B.IsPath := isPath_append_of_inter hB1p hB2p (fun z hz1 hz2 => by
          rcases (mem_support_append_iff _ _ z).1 hz1 with h_p1 | h_b2 <;>
          rcases (mem_support_append_iff _ _ z).1 hz2 with h_p2 | h_a1
          · have hzp2 : z ∈ W''.p₂.support := by simpa [Walk.support_reverse] using h_p2
            rcases W''.h12 z h_p1 hzp2 with hB1' | hB2'
            · exact (h1''.1 ((W''.hp₁_B₁ z h_p1 hB1').symm.trans (W''.hp₂_B₁ z hzp2 hB1'))).elim
            · exact W''.hp₂_B₂ z hzp2 hB2'
          · exact (hα12 z (by simpa [Walk.support_reverse] using h_a1)
              (W''.hp₁_B₁ z h_p1 (hα₁S z (by simpa [Walk.support_reverse] using h_a1)) ▸ Walk.start_mem_support α₂)).elim
          · exact W''.hp₂_B₂ z (by simpa [Walk.support_reverse] using h_p2) (hβ₂'S z (by simpa [Walk.support_reverse] using h_b2))
          · exact (Finset.disjoint_left.1 W''.hB12 (hα₁S z (by simpa [Walk.support_reverse] using h_a1))
              (hβ₂'S z (by simpa [Walk.support_reverse] using h_b2))).elim)
        have hxu1 : x ≠ W''.u₁ := fun heq => hα12 x (Walk.start_mem_support α₁) (heq ▸ Walk.start_mem_support α₂)
        have hlen : 3 ≤ A.length + B.length := by
          have hp1l : 1 ≤ W''.p₁.length := by
            by_contra h0; exact Finset.disjoint_left.1 W''.hB12 W''.hu₁ ((@Walk.eq_of_length_eq_zero _ _ _ _ W''.p₁ (by omega)) ▸ W''.hw₁)
          have hp2l : 1 ≤ W''.p₂.length := by
            by_contra h0; exact Finset.disjoint_left.1 W''.hB12 W''.hu₂ ((@Walk.eq_of_length_eq_zero _ _ _ _ W''.p₂ (by omega)) ▸ W''.hw₂)
          have hp3l : 1 ≤ W''.p₃.length := by
            by_contra h0; exact Finset.disjoint_left.1 W''.hB12 W''.hu₃ ((@Walk.eq_of_length_eq_zero _ _ _ _ W''.p₃ (by omega)) ▸ W''.hw₃)
          simp only [A, B, Walk.length_append, Walk.length_reverse]; omega
        have hcy : (A.append B).IsCycle := isCycle_append_of_inter hA hBp hxu1 hlen (fun z hzA hzB => by
          rcases (mem_support_append_iff _ _ z).1 hzA with ha1 | ha2 <;>
          rcases (mem_support_append_iff _ _ z).1 hzB with hb1 | hb2
          · rcases (mem_support_append_iff _ _ z).1 ha1 with h_Q | h_b1 <;>
            rcases (mem_support_append_iff _ _ z).1 hb1 with h_p1 | h_b2
            · rcases hQ'' z h_Q (by simp [WMCore.coreSet, h_p1]) with hz_e | hz_e <;> subst z
              · exact Or.inr (W''.hp₁_B₁ x h_p1 hx'')
              · exact (hβ12' y (Walk.start_mem_support β₁') (W''.hp₁_B₂ y h_p1 hy'' ▸ Walk.end_mem_support β₂')).elim
            · rcases hQ'' z h_Q (by simp [WMCore.coreSet, Finset.mem_coe.1 (hβ₂'S z (by simpa [Walk.support_reverse] using h_b2))]) with hz_e | hz_e <;> subst z
              · exact (Finset.disjoint_left.1 W''.hB12 hx'' (hβ₂'S x (by simpa [Walk.support_reverse] using h_b2))).elim
              · exact (hβ12' y (Walk.start_mem_support β₁') (by simpa [Walk.support_reverse] using h_b2)).elim
            · exact (hβ12' z h_b1 (W''.hp₁_B₂ z h_p1 (hβ₁'S z h_b1) ▸ Walk.end_mem_support β₂')).elim
            · exact (hβ12' z h_b1 (by simpa [Walk.support_reverse] using h_b2)).elim
          · rcases (mem_support_append_iff _ _ z).1 ha1 with h_Q | h_b1 <;>
            rcases (mem_support_append_iff _ _ z).1 hb2 with h_p2 | h_a1
            · rcases hQ'' z h_Q (by simp [WMCore.coreSet, show z ∈ W''.p₂.support by simpa [Walk.support_reverse] using h_p2]) with hz_e | hz_e <;> subst z
              · exact Or.inl rfl
              · exact (hβ12' y (Walk.start_mem_support β₁')
                  (W''.hp₂_B₂ y (by simpa [Walk.support_reverse] using h_p2) hy'' ▸ Walk.start_mem_support β₂')).elim
            · rcases hQ'' z h_Q (by simp [WMCore.coreSet, Finset.mem_coe.1 (hα₁S z (by simpa [Walk.support_reverse] using h_a1))]) with hz_e | hz_e <;> subst z
              · exact Or.inl rfl
              · exact (Finset.disjoint_left.1 W''.hB12 (hα₁S y (by simpa [Walk.support_reverse] using h_a1)) hy'').elim
            · exact (hβ12' z h_b1 (W''.hp₂_B₂ z (by simpa [Walk.support_reverse] using h_p2) (hβ₁'S z h_b1) ▸ Walk.start_mem_support β₂')).elim
            · exact (Finset.disjoint_left.1 W''.hB12 (hα₁S z (by simpa [Walk.support_reverse] using h_a1)) (hβ₁'S z h_b1)).elim
          · rcases (mem_support_append_iff _ _ z).1 ha2 with h_p3 | h_a2 <;>
            rcases (mem_support_append_iff _ _ z).1 hb1 with h_p1 | h_b2
            · have hzp3 : z ∈ W''.p₃.support := by simpa [Walk.support_reverse] using h_p3
              rcases W''.h13 z h_p1 hzp3 with hB1' | hB2'
              · exact (h1''.2.1 ((W''.hp₁_B₁ z h_p1 hB1').symm.trans (W''.hp₃_B₁ z hzp3 hB1'))).elim
              · exact (h2''.2.2.1 ((W''.hp₁_B₂ z h_p1 hB2').symm.trans (W''.hp₃_B₂ z hzp3 hB2'))).elim
            · exact (hβ12' z (W''.hp₃_B₂ z (by simpa [Walk.support_reverse] using h_p3)
                (hβ₂'S z (by simpa [Walk.support_reverse] using h_b2)) ▸ Walk.end_mem_support β₁')
                (by simpa [Walk.support_reverse] using h_b2)).elim
            · exact Or.inr (W''.hp₁_B₁ z h_p1 (hα₂S z (by simpa [Walk.support_reverse] using h_a2)))
            · exact (Finset.disjoint_left.1 W''.hB12 (hα₂S z (by simpa [Walk.support_reverse] using h_a2))
                (hβ₂'S z (by simpa [Walk.support_reverse] using h_b2))).elim
          · rcases (mem_support_append_iff _ _ z).1 ha2 with h_p3 | h_a2 <;>
            rcases (mem_support_append_iff _ _ z).1 hb2 with h_p2 | h_a1
            · have hzp3 : z ∈ W''.p₃.support := by simpa [Walk.support_reverse] using h_p3
              have hzp2 : z ∈ W''.p₂.support := by simpa [Walk.support_reverse] using h_p2
              rcases W''.h23 z hzp2 hzp3 with hB1' | hB2'
              · exact (h1''.2.2 ((W''.hp₂_B₁ z hzp2 hB1').symm.trans (W''.hp₃_B₁ z hzp3 hB1'))).elim
              · exact (h2''.2.2.2 ((W''.hp₂_B₂ z hzp2 hB2').symm.trans (W''.hp₃_B₂ z hzp3 hB2'))).elim
            · exact (hα12 z (by simpa [Walk.support_reverse] using h_a1)
                (W''.hp₃_B₁ z (by simpa [Walk.support_reverse] using h_p3)
                  (hα₁S z (by simpa [Walk.support_reverse] using h_a1)) ▸ Walk.end_mem_support α₂)).elim
            · exact (hα12 z (W''.hp₂_B₁ z (by simpa [Walk.support_reverse] using h_p2)
                (hα₂S z (by simpa [Walk.support_reverse] using h_a2)) ▸ Walk.end_mem_support α₁)
                (by simpa [Walk.support_reverse] using h_a2)).elim
            · exact (hα12 z (by simpa [Walk.support_reverse] using h_a1) (by simpa [Walk.support_reverse] using h_a2)).elim)
        refine ⟨x, A.append B, hcy, ?_, ?_, ?_⟩
        · exact (mem_support_append_iff _ _ c₁).2 (Or.inr ((mem_support_append_iff _ _ c₁).2
            (Or.inl ((mem_support_append_iff _ _ c₁).2 (Or.inl W''.ha₁)))))
        · exact (mem_support_append_iff _ _ c₂).2 (Or.inr ((mem_support_append_iff _ _ c₂).2
            (Or.inr ((mem_support_append_iff _ _ c₂).2 (Or.inl (by simpa [Walk.support_reverse] using W''.ha₂))))))
        · exact (mem_support_append_iff _ _ c₃).2 (Or.inl ((mem_support_append_iff _ _ c₃).2
            (Or.inr ((mem_support_append_iff _ _ c₃).2 (Or.inl (by simpa [Walk.support_reverse] using W''.ha₃))))))
    rcases two_disjoint_paths_between_pairs h1.1 hx' W'.hu₁ W'.hu₂ W'.hu₃ hxu1 h1.2.2.2 with
      ⟨α₁, α₂, hα₁, hα₂, hα₁S, hα₂S, hα12⟩ | ⟨α₁, α₂, hα₁, hα₂, hα₁S, hα₂S, hα12⟩
    · exact finish W' rfl rfl rfl α₁ α₂ hα₁ hα₂ hα₁S hα₂S hα12 hyw2
    · exact (finish W'.perm23 rfl rfl W'.perm23_coreSet α₁ α₂ hα₁ hα₂ hα₁S hα₂S hα12 hyw3).perm23
  -- Case split on which `wᵢ` (if any) equals `y`.
  by_cases hy1 : y = W.w₁
  · have hxu1 : x ≠ W.u₁ := fun hx1 => hnot (Or.inl ⟨hx1, hy1⟩)
    exact core W rfl rfl rfl hxu1 (hy1 ▸ hB₂_2c.2.1) (hy1 ▸ hB₂_2c.2.2.1)
  · by_cases hy2 : y = W.w₂
    · have hxu2 : x ≠ W.u₂ := fun hx2 => hnot (Or.inr (Or.inl ⟨hx2, hy2⟩))
      exact (core W.perm12 rfl rfl W.perm12_coreSet hxu2 (hy2 ▸ hB₂_2c.2.1.symm) (hy2 ▸ hB₂_2c.2.2.2)).perm12
    · by_cases hy3 : y = W.w₃
      · have hxu3 : x ≠ W.u₃ := fun hx3 => hnot (Or.inr (Or.inr ⟨hx3, hy3⟩))
        let hW' := W.perm23.perm12
        have hW'c : hW'.coreSet = W.coreSet := by
          dsimp only [hW']; rw [WMCore.perm12_coreSet, WMCore.perm23_coreSet]
        exact (core hW' rfl rfl hW'c hxu3 (hy3 ▸ hB₂_2c.2.2.1.symm) (hy3 ▸ hB₂_2c.2.2.2.symm)).perm12.perm23
      · by_cases hx1 : x = W.u₁
        · exact (core W.perm12 rfl rfl W.perm12_coreSet (hx1 ▸ hB₁_2c.2.1) hy1 hy3).perm12
        · exact core W rfl rfl rfl hx1 hy2 hy3

/-- Existence of an initial `WMCore` in any 2-connected graph for three pairwise distinct vertices. -/
private lemma wmCore_exists_initial [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h2 : IsTwoConnected G) {a₁ a₂ a₃ : V}
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hno : ¬ HasCycleThree G a₁ a₂ a₃) :
    Nonempty (WMCore G a₁ a₂ a₃) := by
  have h2S : IsTwoConnectedSet G Finset.univ := (isTwoConnected_iff_isTwoConnectedSet_univ G).1 h2
  obtain ⟨u₀, cy, hcy, ha₁_cy, ha₂_cy, _⟩ :=
    cycle_through_two_of_two_connected_set h2S (Finset.mem_univ a₁) (Finset.mem_univ a₂) h12
  have ha₃_ncy : a₃ ∉ cy.support := fun h => hno ⟨u₀, cy, hcy, ha₁_cy, ha₂_cy, h⟩
  let T : Finset V := cy.support.toFinset
  have hT2 : 2 ≤ T.card := by have := (cycle_isTwoConnectedSet hcy).1; dsimp [T]; omega
  obtain ⟨t₁, ht₁, t₂, ht₂, ht12, q₁, q₂, hq₁, hq₂, _, _, hq₁T, hq₂T, hq12⟩ :=
    menger_two_paths_to_set h2S (Finset.mem_univ a₃) (Finset.subset_univ T)
      (fun h => ha₃_ncy (List.mem_toFinset.1 h)) hT2
  have ht₁_cy : t₁ ∈ cy.support := List.mem_toFinset.1 ht₁
  have ht₂_cy : t₂ ∈ cy.support := List.mem_toFinset.1 ht₂
  obtain ⟨r₁, r₂, hr₁, hr₂, _, _, hcov, hr12⟩ := cycle_split_at_two hcy ht₁_cy ht₂_cy ht12
  have ha₁_in : a₁ ∈ r₁.support ∨ a₁ ∈ r₂.support := (hcov a₁).1 ha₁_cy
  have ha₂_in : a₂ ∈ r₁.support ∨ a₂ ∈ r₂.support := (hcov a₂).1 ha₂_cy
  have ht_na₁ : a₁ ≠ t₁ ∧ a₁ ≠ t₂ := by
    constructor
    · intro heq; subst a₁
      -- If `a₁ = t₁`, then `a₂ ∈ r₁ ∨ a₂ ∈ r₂`: replace that arc with `q₁.rev.append q₂`!
      rcases ha₂_in with ha2r1 | ha2r2
      · exfalso
        have hlen : 3 ≤ (q₁.reverse.append q₂).length + r₁.reverse.length := by
          have hq1l : 1 ≤ q₁.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₁ (by omega)) ▸ ht₁_cy)
          have hq2l : 1 ≤ q₂.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₂ (by omega)) ▸ ht₂_cy)
          have hr1l : 1 ≤ r₁.length := by by_contra h0; exact ht12 (@Walk.eq_of_length_eq_zero _ _ _ _ r₁ (by omega))
          simp only [Walk.length_append, Walk.length_reverse]; omega
        have hqq : (q₁.reverse.append q₂).IsPath := isPath_append_of_inter hq₁.reverse hq₂
          (fun z hz1 hz2 => hq12 z (by simpa [Walk.support_reverse] using hz1) hz2)
        have hcyc := isCycle_append_of_inter hqq hr₁.reverse ht12 hlen (fun z hz1 hz2 => by
          have hzr : z ∈ T := List.mem_toFinset.2 ((hcov z).2 (Or.inl (by simpa [Walk.support_reverse] using hz2)))
          rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | h2
          · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
          · exact Or.inr (hq₂T z h2 hzr))
        exact hno ⟨t₁, _, hcyc,
          (mem_support_append_iff _ _ t₁).2 (Or.inr (Walk.end_mem_support _)),
          (mem_support_append_iff _ _ a₂).2 (Or.inr (by simpa [Walk.support_reverse] using ha2r1)),
          (mem_support_append_iff _ _ a₃).2 (Or.inl ((mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))))⟩
      · exfalso
        have hlen : 3 ≤ (q₁.reverse.append q₂).length + r₂.reverse.length := by
          have hq1l : 1 ≤ q₁.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₁ (by omega)) ▸ ht₁_cy)
          have hq2l : 1 ≤ q₂.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₂ (by omega)) ▸ ht₂_cy)
          have hr2l : 1 ≤ r₂.length := by by_contra h0; exact ht12 (@Walk.eq_of_length_eq_zero _ _ _ _ r₂ (by omega))
          simp only [Walk.length_append, Walk.length_reverse]; omega
        have hqq : (q₁.reverse.append q₂).IsPath := isPath_append_of_inter hq₁.reverse hq₂
          (fun z hz1 hz2 => hq12 z (by simpa [Walk.support_reverse] using hz1) hz2)
        have hcyc := isCycle_append_of_inter hqq hr₂.reverse ht12 hlen (fun z hz1 hz2 => by
          have hzr : z ∈ T := List.mem_toFinset.2 ((hcov z).2 (Or.inr (by simpa [Walk.support_reverse] using hz2)))
          rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | h2
          · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
          · exact Or.inr (hq₂T z h2 hzr))
        exact hno ⟨t₁, _, hcyc,
          (mem_support_append_iff _ _ t₁).2 (Or.inr (Walk.end_mem_support _)),
          (mem_support_append_iff _ _ a₂).2 (Or.inr (by simpa [Walk.support_reverse] using ha2r2)),
          (mem_support_append_iff _ _ a₃).2 (Or.inl ((mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))))⟩
    · intro heq; subst a₁
      have hqq : (q₁.reverse.append q₂).IsPath := isPath_append_of_inter hq₁.reverse hq₂
        (fun z hz1 hz2 => hq12 z (by simpa [Walk.support_reverse] using hz1) hz2)
      rcases ha₂_in with ha2r1 | ha2r2
      · exfalso
        have hlen : 3 ≤ (q₁.reverse.append q₂).length + r₁.reverse.length := by
          have hq1l : 1 ≤ q₁.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₁ (by omega)) ▸ ht₁_cy)
          have hq2l : 1 ≤ q₂.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₂ (by omega)) ▸ ht₂_cy)
          have hr1l : 1 ≤ r₁.length := by by_contra h0; exact ht12 (@Walk.eq_of_length_eq_zero _ _ _ _ r₁ (by omega))
          simp only [Walk.length_append, Walk.length_reverse]; omega
        have hcyc := isCycle_append_of_inter hqq hr₁.reverse ht12 hlen (fun z hz1 hz2 => by
          have hzr : z ∈ T := List.mem_toFinset.2 ((hcov z).2 (Or.inl (by simpa [Walk.support_reverse] using hz2)))
          rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | h2
          · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
          · exact Or.inr (hq₂T z h2 hzr))
        exact hno ⟨t₁, _, hcyc,
          (mem_support_append_iff _ _ t₂).2 (Or.inr (Walk.start_mem_support _)),
          (mem_support_append_iff _ _ a₂).2 (Or.inr (by simpa [Walk.support_reverse] using ha2r1)),
          (mem_support_append_iff _ _ a₃).2 (Or.inl ((mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))))⟩
      · exfalso
        have hlen : 3 ≤ (q₁.reverse.append q₂).length + r₂.reverse.length := by
          have hq1l : 1 ≤ q₁.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₁ (by omega)) ▸ ht₁_cy)
          have hq2l : 1 ≤ q₂.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₂ (by omega)) ▸ ht₂_cy)
          have hr2l : 1 ≤ r₂.length := by by_contra h0; exact ht12 (@Walk.eq_of_length_eq_zero _ _ _ _ r₂ (by omega))
          simp only [Walk.length_append, Walk.length_reverse]; omega
        have hcyc := isCycle_append_of_inter hqq hr₂.reverse ht12 hlen (fun z hz1 hz2 => by
          have hzr : z ∈ T := List.mem_toFinset.2 ((hcov z).2 (Or.inr (by simpa [Walk.support_reverse] using hz2)))
          rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | h2
          · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
          · exact Or.inr (hq₂T z h2 hzr))
        exact hno ⟨t₁, _, hcyc,
          (mem_support_append_iff _ _ t₂).2 (Or.inr (Walk.start_mem_support _)),
          (mem_support_append_iff _ _ a₂).2 (Or.inr (by simpa [Walk.support_reverse] using ha2r2)),
          (mem_support_append_iff _ _ a₃).2 (Or.inl ((mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))))⟩
  have ht_na₂ : a₂ ≠ t₁ ∧ a₂ ≠ t₂ := by
    constructor
    · intro heq; subst a₂
      have hqq : (q₁.reverse.append q₂).IsPath := isPath_append_of_inter hq₁.reverse hq₂
        (fun z hz1 hz2 => hq12 z (by simpa [Walk.support_reverse] using hz1) hz2)
      rcases ha₁_in with ha1r1 | ha1r2
      · have hlen : 3 ≤ (q₁.reverse.append q₂).length + r₁.reverse.length := by
          have hq1l : 1 ≤ q₁.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₁ (by omega)) ▸ ht₁_cy)
          have hq2l : 1 ≤ q₂.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₂ (by omega)) ▸ ht₂_cy)
          have hr1l : 1 ≤ r₁.length := by by_contra h0; exact ht12 (@Walk.eq_of_length_eq_zero _ _ _ _ r₁ (by omega))
          simp only [Walk.length_append, Walk.length_reverse]; omega
        have hcyc := isCycle_append_of_inter hqq hr₁.reverse ht12 hlen (fun z hz1 hz2 => by
          have hzr : z ∈ T := List.mem_toFinset.2 ((hcov z).2 (Or.inl (by simpa [Walk.support_reverse] using hz2)))
          rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | h2
          · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
          · exact Or.inr (hq₂T z h2 hzr))
        exact hno ⟨t₁, _, hcyc,
          (mem_support_append_iff _ _ a₁).2 (Or.inr (by simpa [Walk.support_reverse] using ha1r1)),
          (mem_support_append_iff _ _ t₁).2 (Or.inr (Walk.end_mem_support _)),
          (mem_support_append_iff _ _ a₃).2 (Or.inl ((mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))))⟩
      · have hlen : 3 ≤ (q₁.reverse.append q₂).length + r₂.reverse.length := by
          have hq1l : 1 ≤ q₁.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₁ (by omega)) ▸ ht₁_cy)
          have hq2l : 1 ≤ q₂.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₂ (by omega)) ▸ ht₂_cy)
          have hr2l : 1 ≤ r₂.length := by by_contra h0; exact ht12 (@Walk.eq_of_length_eq_zero _ _ _ _ r₂ (by omega))
          simp only [Walk.length_append, Walk.length_reverse]; omega
        have hcyc := isCycle_append_of_inter hqq hr₂.reverse ht12 hlen (fun z hz1 hz2 => by
          have hzr : z ∈ T := List.mem_toFinset.2 ((hcov z).2 (Or.inr (by simpa [Walk.support_reverse] using hz2)))
          rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | h2
          · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
          · exact Or.inr (hq₂T z h2 hzr))
        exact hno ⟨t₁, _, hcyc,
          (mem_support_append_iff _ _ a₁).2 (Or.inr (by simpa [Walk.support_reverse] using ha1r2)),
          (mem_support_append_iff _ _ t₁).2 (Or.inr (Walk.end_mem_support _)),
          (mem_support_append_iff _ _ a₃).2 (Or.inl ((mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))))⟩
    · intro heq; subst a₂
      have hqq : (q₁.reverse.append q₂).IsPath := isPath_append_of_inter hq₁.reverse hq₂
        (fun z hz1 hz2 => hq12 z (by simpa [Walk.support_reverse] using hz1) hz2)
      rcases ha₁_in with ha1r1 | ha1r2
      · have hlen : 3 ≤ (q₁.reverse.append q₂).length + r₁.reverse.length := by
          have hq1l : 1 ≤ q₁.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₁ (by omega)) ▸ ht₁_cy)
          have hq2l : 1 ≤ q₂.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₂ (by omega)) ▸ ht₂_cy)
          have hr1l : 1 ≤ r₁.length := by by_contra h0; exact ht12 (@Walk.eq_of_length_eq_zero _ _ _ _ r₁ (by omega))
          simp only [Walk.length_append, Walk.length_reverse]; omega
        have hcyc := isCycle_append_of_inter hqq hr₁.reverse ht12 hlen (fun z hz1 hz2 => by
          have hzr : z ∈ T := List.mem_toFinset.2 ((hcov z).2 (Or.inl (by simpa [Walk.support_reverse] using hz2)))
          rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | h2
          · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
          · exact Or.inr (hq₂T z h2 hzr))
        exact hno ⟨t₁, _, hcyc,
          (mem_support_append_iff _ _ a₁).2 (Or.inr (by simpa [Walk.support_reverse] using ha1r1)),
          (mem_support_append_iff _ _ t₂).2 (Or.inr (Walk.start_mem_support _)),
          (mem_support_append_iff _ _ a₃).2 (Or.inl ((mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))))⟩
      · have hlen : 3 ≤ (q₁.reverse.append q₂).length + r₂.reverse.length := by
          have hq1l : 1 ≤ q₁.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₁ (by omega)) ▸ ht₁_cy)
          have hq2l : 1 ≤ q₂.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₂ (by omega)) ▸ ht₂_cy)
          have hr2l : 1 ≤ r₂.length := by by_contra h0; exact ht12 (@Walk.eq_of_length_eq_zero _ _ _ _ r₂ (by omega))
          simp only [Walk.length_append, Walk.length_reverse]; omega
        have hcyc := isCycle_append_of_inter hqq hr₂.reverse ht12 hlen (fun z hz1 hz2 => by
          have hzr : z ∈ T := List.mem_toFinset.2 ((hcov z).2 (Or.inr (by simpa [Walk.support_reverse] using hz2)))
          rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | h2
          · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
          · exact Or.inr (hq₂T z h2 hzr))
        exact hno ⟨t₁, _, hcyc,
          (mem_support_append_iff _ _ a₁).2 (Or.inr (by simpa [Walk.support_reverse] using ha1r2)),
          (mem_support_append_iff _ _ t₂).2 (Or.inr (Walk.start_mem_support _)),
          (mem_support_append_iff _ _ a₃).2 (Or.inl ((mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))))⟩
  -- Both `a₁` and `a₂` must lie on the same arc (else `r₁` + `r₂`? Wait: replace the other arc with `q₁.rev ++ q₂`!).
  have hmk : ∀ (p₁ p₂ : G.Walk t₁ t₂), p₁.IsPath → p₂.IsPath →
      a₁ ∈ p₁.support → a₂ ∈ p₂.support →
      (∀ x ∈ p₁.support, x ∈ p₂.support → x = t₁ ∨ x = t₂) →
      (∀ x ∈ p₁.support, x ∈ cy.support) → (∀ x ∈ p₂.support, x ∈ cy.support) →
      Nonempty (WMCore G a₁ a₂ a₃) := by
    intro p₁ p₂ hp₁ hp₂ ha1p ha2p hp12 hp1c hp2c
    let p₃ : G.Walk t₁ t₂ := q₁.reverse.append q₂
    have hp₃ : p₃.IsPath := isPath_append_of_inter hq₁.reverse hq₂
      (fun z hz1 hz2 => hq12 z (by simpa [Walk.support_reverse] using hz1) hz2)
    have hq_T : ∀ z ∈ p₃.support, z ∈ T → z = t₁ ∨ z = t₂ := fun z hz hzr => by
      rcases (mem_support_append_iff _ _ z).1 hz with h1 | h2
      · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
      · exact Or.inr (hq₂T z h2 hzr)
    exact ⟨{
      B₁ := {t₁}, B₂ := {t₂}
      u₁ := t₁, u₂ := t₁, u₃ := t₁
      w₁ := t₂, w₂ := t₂, w₃ := t₂
      p₁ := p₁, p₂ := p₂, p₃ := p₃
      hB₁_ne := Finset.singleton_nonempty t₁
      hB₂_ne := Finset.singleton_nonempty t₂
      hB12 := Finset.disjoint_singleton.2 ht12
      hu₁ := by simp, hu₂ := by simp, hu₃ := by simp
      hw₁ := by simp, hw₂ := by simp, hw₃ := by simp
      hB₁_shape := Or.inl ⟨by simp, rfl, rfl⟩
      hB₂_shape := Or.inl ⟨by simp, rfl, rfl⟩
      hp₁ := hp₁, hp₂ := hp₂, hp₃ := hp₃
      ha₁ := ha1p, ha₂ := ha2p
      ha₃ := (mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))
      ha₁_out := ⟨by simp [ht_na₁.1], by simp [ht_na₁.2]⟩
      ha₂_out := ⟨by simp [ht_na₂.1], by simp [ht_na₂.2]⟩
      ha₃_out := ⟨by simp; exact fun h => ha₃_ncy (h ▸ ht₁_cy), by simp; exact fun h => ha₃_ncy (h ▸ ht₂_cy)⟩
      hp₁_B₁ := fun x _ hx => by simpa using hx
      hp₁_B₂ := fun x _ hx => by simpa using hx
      hp₂_B₁ := fun x _ hx => by simpa using hx
      hp₂_B₂ := fun x _ hx => by simpa using hx
      hp₃_B₁ := fun x _ hx => by simpa using hx
      hp₃_B₂ := fun x _ hx => by simpa using hx
      h12 := fun x hx1 hx2 => by
        rcases hp12 x hx1 hx2 with rfl | rfl <;> simp
      h13 := fun x hx1 hx3 => by
        rcases hq_T x hx3 (List.mem_toFinset.2 (hp1c x hx1)) with rfl | rfl <;> simp
      h23 := fun x hx2 hx3 => by
        rcases hq_T x hx3 (List.mem_toFinset.2 (hp2c x hx2)) with rfl | rfl <;> simp
    }⟩
  rcases ha₁_in with h1_1 | h1_2 <;> rcases ha₂_in with h2_1 | h2_2
  · -- Both `a₁, a₂` lie on `r₁`: contradiction! `r₁ ++ q₂.rev ++ q₁` is a cycle through `a₁, a₂, a₃`!
    exfalso
    have hqq : (q₁.reverse.append q₂).IsPath := isPath_append_of_inter hq₁.reverse hq₂
      (fun z hz1 hz2 => hq12 z (by simpa [Walk.support_reverse] using hz1) hz2)
    have hlen : 3 ≤ (q₁.reverse.append q₂).length + r₁.reverse.length := by
      have hq1l : 1 ≤ q₁.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₁ (by omega)) ▸ ht₁_cy)
      have hq2l : 1 ≤ q₂.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₂ (by omega)) ▸ ht₂_cy)
      have hr1l : 1 ≤ r₁.length := by by_contra h0; exact ht12 (@Walk.eq_of_length_eq_zero _ _ _ _ r₁ (by omega))
      simp only [Walk.length_append, Walk.length_reverse]; omega
    have hcyc := isCycle_append_of_inter hqq hr₁.reverse ht12 hlen (fun z hz1 hz2 => by
      have hzr : z ∈ T := List.mem_toFinset.2 ((hcov z).2 (Or.inl (by simpa [Walk.support_reverse] using hz2)))
      rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | h2
      · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
      · exact Or.inr (hq₂T z h2 hzr))
    exact hno ⟨t₁, _, hcyc,
      (mem_support_append_iff _ _ a₁).2 (Or.inr (by simpa [Walk.support_reverse] using h1_1)),
      (mem_support_append_iff _ _ a₂).2 (Or.inr (by simpa [Walk.support_reverse] using h2_1)),
      (mem_support_append_iff _ _ a₃).2 (Or.inl ((mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))))⟩
  · exact hmk r₁ r₂ hr₁ hr₂ h1_1 h2_2 hr12 (fun x hx => (hcov x).2 (Or.inl hx)) (fun x hx => (hcov x).2 (Or.inr hx))
  · exact hmk r₂ r₁ hr₂ hr₁ h1_2 h2_1 (fun x hx1 hx2 => hr12 x hx2 hx1)
      (fun x hx => (hcov x).2 (Or.inr hx)) (fun x hx => (hcov x).2 (Or.inl hx))
  · exfalso
    have hqq : (q₁.reverse.append q₂).IsPath := isPath_append_of_inter hq₁.reverse hq₂
      (fun z hz1 hz2 => hq12 z (by simpa [Walk.support_reverse] using hz1) hz2)
    have hlen : 3 ≤ (q₁.reverse.append q₂).length + r₂.reverse.length := by
      have hq1l : 1 ≤ q₁.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₁ (by omega)) ▸ ht₁_cy)
      have hq2l : 1 ≤ q₂.length := by by_contra h0; exact ha₃_ncy ((@Walk.eq_of_length_eq_zero _ _ _ _ q₂ (by omega)) ▸ ht₂_cy)
      have hr2l : 1 ≤ r₂.length := by by_contra h0; exact ht12 (@Walk.eq_of_length_eq_zero _ _ _ _ r₂ (by omega))
      simp only [Walk.length_append, Walk.length_reverse]; omega
    have hcyc := isCycle_append_of_inter hqq hr₂.reverse ht12 hlen (fun z hz1 hz2 => by
      have hzr : z ∈ T := List.mem_toFinset.2 ((hcov z).2 (Or.inr (by simpa [Walk.support_reverse] using hz2)))
      rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | h2
      · exact Or.inl (hq₁T z (by simpa [Walk.support_reverse] using h1) hzr)
      · exact Or.inr (hq₂T z h2 hzr))
    exact hno ⟨t₁, _, hcyc,
      (mem_support_append_iff _ _ a₁).2 (Or.inr (by simpa [Walk.support_reverse] using h1_2)),
      (mem_support_append_iff _ _ a₂).2 (Or.inr (by simpa [Walk.support_reverse] using h2_2)),
      (mem_support_append_iff _ _ a₃).2 (Or.inl ((mem_support_append_iff _ _ a₃).2 (Or.inr (Walk.start_mem_support q₂))))⟩

/-- Shortcut lemma: from a walk `r` inside `(B₁ ∪ B₂)ᶜ` joining a vertex of `pᵢ^\circ` to a
vertex of `pⱼ^\circ` (`i ≠ j`), extract two distinct branches `α ≠ β`, vertices `q₁ ∈ p_α^\circ`,
`q₂ ∈ p_β^\circ`, and a simple path `Q : q₁ → q₂` internally disjoint from `W.coreSet`. -/
private lemma wmCore_extract_cross_path [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a₁ a₂ a₃ : V} (W : WMCore G a₁ a₂ a₃)
    (hmax : ∀ W' : WMCore G a₁ a₂ a₃, W'.metric ≤ W.metric)
    (hno : ¬ HasCycleThree G a₁ a₂ a₃) :
    ∀ {s t : V} (r : G.Walk s t),
      (∀ z ∈ r.support, z ∉ W.B₁ ∧ z ∉ W.B₂) →
      (s ∈ W.p₁.support ∧ t ∈ W.p₂.support) ∨
      (s ∈ W.p₁.support ∧ t ∈ W.p₃.support) ∨
      (s ∈ W.p₂.support ∧ t ∈ W.p₃.support) →
      False := by
  have no_direct : ∀ {b₁ b₂ b₃ : V} (W' : WMCore G b₁ b₂ b₃),
      (∀ W'' : WMCore G b₁ b₂ b₃, W''.metric ≤ W'.metric) →
      ¬ HasCycleThree G b₁ b₂ b₃ →
      ∀ {q₁ q₂ : V}, q₁ ∈ W'.p₁.support → q₂ ∈ W'.p₂.support →
      q₁ ∉ W'.B₁ ∧ q₁ ∉ W'.B₂ → q₂ ∉ W'.B₁ ∧ q₂ ∉ W'.B₂ →
      ∀ (Q : G.Walk q₁ q₂), Q.IsPath →
      (∀ z ∈ Q.support, z ∈ W'.coreSet → z = q₁ ∨ z = q₂) →
      False := by
    intro b₁ b₂ b₃ W' hmax' hno' q₁ q₂ hq₁p hq₂p hq₁nB hq₂nB Q hQ hQint
    have h1 := (mem_support_append_iff _ _ q₁).1 ((Walk.take_spec W'.p₁ W'.ha₁).symm ▸ hq₁p)
    have h2 := (mem_support_append_iff _ _ q₂).1 ((Walk.take_spec W'.p₂ W'.ha₂).symm ▸ hq₂p)
    rcases h1 with h1pre | h1suf <;> rcases h2 with h2pre | h2suf
    · by_cases h1a : q₁ = b₁
      · subst q₁
        have ha1r : b₁ ∈ (W'.swap.p₁.takeUntil b₁ W'.swap.ha₁).support :=
          ((mem_takeUntil_reverse_iff W'.hp₁ W'.ha₁ W'.ha₁).1).2 (Walk.start_mem_support _)
        have hq2r : q₂ ∈ (W'.swap.p₂.dropUntil b₁ |> fun _ => W'.swap.p₂.dropUntil b₂ W'.swap.ha₂).support :=
          ((mem_takeUntil_reverse_iff W'.hp₂ W'.ha₂ hq₂p).2).2 h2pre
        exact hno' (wmCore_cycle_of_cross W'.swap ha1r hq2r hq₁nB.symm hq₂nB.symm Q hQ
          (fun z hz hzc => hQint z hz (W'.swap_coreSet ▸ hzc)))
      · by_cases h2a : q₂ = b₂
        · subst q₂
          exact hno' (wmCore_cycle_of_cross W' h1pre (Walk.start_mem_support _) hq₁nB hq₂nB Q hQ hQint)
        · obtain ⟨W'', hlt⟩ := wmCore_grow_B1_of_pair W' h1pre h2pre h1a h2a hq₁nB hq₂nB Q hQ hQint
          have := hmax' W''; omega
    · exact hno' (wmCore_cycle_of_cross W' h1pre h2suf hq₁nB hq₂nB Q hQ hQint)
    · have hq1r : q₁ ∈ (W'.swap.p₁.takeUntil b₁ W'.swap.ha₁).support :=
        ((mem_takeUntil_reverse_iff W'.hp₁ W'.ha₁ hq₁p).1).2 h1suf
      have hq2r : q₂ ∈ (W'.swap.p₂.dropUntil b₂ W'.swap.ha₂).support :=
        ((mem_takeUntil_reverse_iff W'.hp₂ W'.ha₂ hq₂p).2).2 h2pre
      exact hno' (wmCore_cycle_of_cross W'.swap hq1r hq2r hq₁nB.symm hq₂nB.symm Q hQ
        (fun z hz hzc => hQint z hz (W'.swap_coreSet ▸ hzc)))
    · have hq1r : q₁ ∈ (W'.swap.p₁.takeUntil b₁ W'.swap.ha₁).support :=
        ((mem_takeUntil_reverse_iff W'.hp₁ W'.ha₁ hq₁p).1).2 h1suf
      have hq2r : q₂ ∈ (W'.swap.p₂.takeUntil b₂ W'.swap.ha₂).support :=
        ((mem_takeUntil_reverse_iff W'.hp₂ W'.ha₂ hq₂p).1).2 h2suf
      by_cases h1a : q₁ = b₁
      · subst q₁
        exact hno' (wmCore_cycle_of_cross W' (Walk.end_mem_support _) h2suf hq₁nB hq₂nB Q hQ hQint)
      · by_cases h2a : q₂ = b₂
        · subst q₂
          exact hno' (wmCore_cycle_of_cross W'.swap hq1r (Walk.start_mem_support _) hq₁nB.symm hq₂nB.symm Q hQ
            (fun z hz hzc => hQint z hz (W'.swap_coreSet ▸ hzc)))
        · obtain ⟨W'', hlt⟩ := wmCore_grow_B1_of_pair W'.swap hq1r hq2r h1a h2a hq₁nB.symm hq₂nB.symm Q hQ
            (fun z hz hzc => hQint z hz (W'.swap_coreSet ▸ hzc))
          have := hmax' W''.swap
          have hmeq : W''.swap.metric = W''.metric := W''.swap_metric
          have hseq : W'.swap.metric = W'.metric := W'.swap_metric
          omega
  -- Strong induction on `r.length` for arbitrary `i ≠ j` (encoded via `Fin 3`).
  let inP (i : Fin 3) (v : V) : Prop :=
    match i with | 0 => v ∈ W.p₁.support | 1 => v ∈ W.p₂.support | 2 => v ∈ W.p₃.support
  have aux : ∀ d : ℕ, ∀ (i j : Fin 3) (_ : i ≠ j) {s t : V} (r : G.Walk s t),
      r.length ≤ d → (∀ z ∈ r.support, z ∉ W.B₁ ∧ z ∉ W.B₂) →
      inP i s → inP j t → False := by
    intro d
    induction d with
    | zero =>
      intro i j hij s t r hlen hrnB hsi htj
      have hst : s = t := @Walk.eq_of_length_eq_zero _ _ _ _ r (by omega)
      subst t
      have hsnB := hrnB s (Walk.start_mem_support r)
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact (W.h12 s hsi htj).elim hsnB.1 hsnB.2
      · exact (W.h13 s hsi htj).elim hsnB.1 hsnB.2
      · exact (W.h12 s htj hsi).elim hsnB.1 hsnB.2
      · exact (hij rfl).elim
      · exact (W.h23 s hsi htj).elim hsnB.1 hsnB.2
      · exact (W.h13 s htj hsi).elim hsnB.1 hsnB.2
      · exact (W.h23 s htj hsi).elim hsnB.1 hsnB.2
      · exact (hij rfl).elim
    | succ d ih =>
      intro i j hij s t r hlen hrnB hsi htj
      have hsnB := hrnB s (Walk.start_mem_support r)
      have htnB := hrnB t (Walk.end_mem_support r)
      cases r with
      | nil =>
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact (W.h12 s hsi htj).elim hsnB.1 hsnB.2
        · exact (W.h13 s hsi htj).elim hsnB.1 hsnB.2
        · exact (W.h12 s htj hsi).elim hsnB.1 hsnB.2
        · exact (hij rfl).elim
        · exact (W.h23 s hsi htj).elim hsnB.1 hsnB.2
        · exact (W.h13 s htj hsi).elim hsnB.1 hsnB.2
        · exact (W.h23 s htj hsi).elim hsnB.1 hsnB.2
        · exact (hij rfl).elim
      | @cons s s' t h rest =>
        have ht_core : t ∈ W.coreSet := by
          fin_cases j <;> simp only [WMCore.coreSet, Finset.mem_union, List.mem_toFinset] <;> dsimp only [inP] at htj <;> tauto
        obtain ⟨z, hzc, q, hq, hqsub, hqfirst⟩ := first_hit_in_set rest (W.coreSet : Set V) ht_core
        have hznB : z ∉ W.B₁ ∧ z ∉ W.B₂ := hrnB z (List.mem_cons_of_mem s (hqsub z (Walk.end_mem_support q)))
        have hz_mem : z ∈ W.p₁.support ∨ z ∈ W.p₂.support ∨ z ∈ W.p₃.support := by
          simp only [Finset.mem_coe, WMCore.coreSet, Finset.mem_union, List.mem_toFinset] at hzc
          rcases hzc with (((h1 | h2) | h3) | h4) | h5
          · exact (hznB.1 h1).elim
          · exact (hznB.2 h2).elim
          · exact Or.inl h3
          · exact Or.inr (Or.inl h4)
          · exact Or.inr (Or.inr h5)
        obtain ⟨k, hzk⟩ : ∃ k : Fin 3, inP k z := by
          rcases hz_mem with h1 | h2 | h3
          · exact ⟨0, h1⟩
          · exact ⟨1, h2⟩
          · exact ⟨2, h3⟩
        by_cases hki : k = i
        · subst k
          have hz_rest : z ∈ rest.support := hqsub z (Walk.end_mem_support q)
          have hsub_len : (rest.dropUntil z hz_rest).length ≤ d := by
            have := Walk.length_dropUntil_le_length rest hz_rest
            simp at hlen; omega
          exact ih i j hij (rest.dropUntil z hz_rest) hsub_len
            (fun y hy => hrnB y (List.mem_cons_of_mem s (Walk.support_dropUntil_subset_support _ _ hy)))
            hzk htj
        · have hs_core : s ∈ W.coreSet := by
            fin_cases i <;> dsimp [inP] at hsi <;> simp [WMCore.coreSet, hsi]
          have hs_nq : s ∉ q.support := fun hsq => by
            have hsz := hqfirst s hsq hs_core
            subst s
            fin_cases i <;> fin_cases k
            · exact (hki rfl).elim
            · exact (W.h12 z hsi hzk).elim hznB.1 hznB.2
            · exact (W.h13 z hsi hzk).elim hznB.1 hznB.2
            · exact (W.h12 z hzk hsi).elim hznB.1 hznB.2
            · exact (hki rfl).elim
            · exact (W.h23 z hsi hzk).elim hznB.1 hznB.2
            · exact (W.h13 z hzk hsi).elim hznB.1 hznB.2
            · exact (W.h23 z hzk hsi).elim hznB.1 hznB.2
            · exact (hki rfl).elim
          let Q : G.Walk s z := .cons h q
          have hQ : Q.IsPath := by
            rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]; exact ⟨hs_nq, hq.support_nodup⟩
          have hQint : ∀ y ∈ Q.support, y ∈ W.coreSet → y = s ∨ y = z := fun y hy hyc => by
            simp only [Q, Walk.support_cons, List.mem_cons] at hy
            rcases hy with rfl | hy'
            · exact Or.inl rfl
            · exact Or.inr (hqfirst y hy' hyc)
          fin_cases i <;> fin_cases k
          · exact (hki rfl).elim
          · exact no_direct W hmax hno hsi hzk hsnB hznB Q hQ hQint
          · exact no_direct W.perm23 (fun W' => by
              have := hmax W'.perm23; simpa [WMCore.perm23_metric] using this)
              (fun hc => hno hc.perm23) hsi hzk hsnB hznB Q hQ
              (fun y hy hyc => hQint y hy (W.perm23_coreSet ▸ hyc))
          · exact no_direct W.perm12 (fun W' => by
              have := hmax W'.perm12; simpa [WMCore.perm12_metric] using this)
              (fun hc => hno hc.perm12) hsi hzk hsnB hznB Q hQ
              (fun y hy hyc => hQint y hy (W.perm12_coreSet ▸ hyc))
          · exact (hki rfl).elim
          · exact no_direct W.perm12.perm23 (fun W' => by
              have := hmax W'.perm23.perm12; simpa [WMCore.perm12_metric, WMCore.perm23_metric] using this)
              (fun hc => hno hc.perm23.perm12) hsi hzk hsnB hznB Q hQ
              (fun y hy hyc => hQint y hy (by rwa [WMCore.perm23_coreSet, WMCore.perm12_coreSet] at hyc))
          · exact no_direct W.perm23.perm12 (fun W' => by
              have := hmax W'.perm12.perm23; simpa [WMCore.perm12_metric, WMCore.perm23_metric] using this)
              (fun hc => hno hc.perm12.perm23) hsi hzk hsnB hznB Q hQ
              (fun y hy hyc => hQint y hy (by rwa [WMCore.perm12_coreSet, WMCore.perm23_coreSet] at hyc))
          · exact no_direct W.perm23.perm12.perm23 (fun W' => by
              have := hmax W'.perm23.perm12.perm23; simpa [WMCore.perm12_metric, WMCore.perm23_metric] using this)
              (fun hc => hno hc.perm23.perm12.perm23) hsi hzk hsnB hznB Q hQ
              (fun y hy hyc => hQint y hy (by rwa [WMCore.perm23_coreSet, WMCore.perm12_coreSet, WMCore.perm23_coreSet] at hyc))
          · exact (hki rfl).elim
  intro s t r hrnB hcase
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · exact aux r.length 0 1 (by decide) r le_rfl hrnB h1 h2
  · exact aux r.length 0 2 (by decide) r le_rfl hrnB h1 h3
  · exact aux r.length 1 2 (by decide) r le_rfl hrnB h2 h3

/-- Watkins–Mesner (1967): if `G` is 2-connected and three pairwise distinct vertices `a, b, c` lie
on no common cycle in `G`, then `G` admits a `WatkinsMesnerDecomp G a b c`. -/
theorem watkins_mesner [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h2 : IsTwoConnected G) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hno : ¬ HasCycleThree G a b c) :
    Nonempty (WatkinsMesnerDecomp G a b c) := by
  classical
  -- Obtain a metric-maximal `WMCore G a b c`.
  have hex : Nonempty (WMCore G a b c) := wmCore_exists_initial h2 hab hac hbc hno
  have ⟨W, hmax⟩ : ∃ W : WMCore G a b c, ∀ W' : WMCore G a b c, W'.metric ≤ W.metric := by
    have hfin : ∃ m : ℕ, (∃ W : WMCore G a b c, W.metric = m) ∧
        ∀ m' > m, ¬ ∃ W' : WMCore G a b c, W'.metric = m' := by
      let S : Finset ℕ := (Finset.range (5 * Fintype.card V + 1)).filter
        (fun m => ∃ W : WMCore G a b c, W.metric = m)
      have hSne : S.Nonempty := by
        rcases hex with ⟨W₀⟩
        exact ⟨W₀.metric, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le W₀.metric_le), W₀, rfl⟩⟩
      refine ⟨S.max' hSne, (Finset.mem_filter.1 (Finset.max'_mem S hSne)).2, ?_⟩
      intro m' hm' ⟨W', hW'⟩
      have hm'_in : m' ∈ S := Finset.mem_filter.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hW' ▸ W'.metric_le)), W', hW'⟩
      exact absurd (Finset.le_max' S m' hm'_in) (by omega)
    rcases hfin with ⟨m, ⟨W, hWm⟩, htop⟩
    refine ⟨W, fun W' => ?_⟩
    by_contra hlt
    exact htop W'.metric (by omega) ⟨W', rfl⟩
  let outB : Set V := ((W.B₁ ∪ W.B₂ : Finset V) : Set V)ᶜ
  let K₀₁ : Finset V := Finset.univ.filter fun x =>
    x ∉ W.B₁ ∧ x ∉ W.B₂ ∧ ∃ q ∈ W.p₁.support, q ∉ W.B₁ ∧ q ∉ W.B₂ ∧ HasPathIn G outB q x
  let K₀₂ : Finset V := Finset.univ.filter fun x =>
    x ∉ W.B₁ ∧ x ∉ W.B₂ ∧ ∃ q ∈ W.p₂.support, q ∉ W.B₁ ∧ q ∉ W.B₂ ∧ HasPathIn G outB q x
  let K₀₃ : Finset V := Finset.univ.filter fun x =>
    x ∉ W.B₁ ∧ x ∉ W.B₂ ∧ ∃ q ∈ W.p₃.support, q ∉ W.B₁ ∧ q ∉ W.B₂ ∧ HasPathIn G outB q x
  have houtB : ∀ {z : V}, z ∈ outB ↔ z ∉ W.B₁ ∧ z ∉ W.B₂ := by
    intro z; simp [outB]
  have hdisj12 : Disjoint K₀₁ K₀₂ := Finset.disjoint_left.2 fun x hx1 hx2 => by
    obtain ⟨_, _, q₁, hq₁, _, _, ⟨r₁, _, hr₁S⟩⟩ := (Finset.mem_filter.1 hx1).2
    obtain ⟨_, _, q₂, hq₂, _, _, ⟨r₂, _, hr₂S⟩⟩ := (Finset.mem_filter.1 hx2).2
    exact wmCore_extract_cross_path W hmax hno (r₁.append r₂.reverse)
      (fun z hz => (mem_support_append_iff _ _ z).1 hz |>.elim
        (fun h => houtB.1 (hr₁S z h))
        (fun h => houtB.1 (hr₂S z (by simpa [Walk.support_reverse] using h))))
      (Or.inl ⟨hq₁, hq₂⟩)
  have hdisj13 : Disjoint K₀₁ K₀₃ := Finset.disjoint_left.2 fun x hx1 hx3 => by
    obtain ⟨_, _, q₁, hq₁, _, _, ⟨r₁, _, hr₁S⟩⟩ := (Finset.mem_filter.1 hx1).2
    obtain ⟨_, _, q₃, hq₃, _, _, ⟨r₃, _, hr₃S⟩⟩ := (Finset.mem_filter.1 hx3).2
    exact wmCore_extract_cross_path W hmax hno (r₁.append r₃.reverse)
      (fun z hz => (mem_support_append_iff _ _ z).1 hz |>.elim
        (fun h => houtB.1 (hr₁S z h))
        (fun h => houtB.1 (hr₃S z (by simpa [Walk.support_reverse] using h))))
      (Or.inr (Or.inl ⟨hq₁, hq₃⟩))
  have hdisj23 : Disjoint K₀₂ K₀₃ := Finset.disjoint_left.2 fun x hx2 hx3 => by
    obtain ⟨_, _, q₂, hq₂, _, _, ⟨r₂, _, hr₂S⟩⟩ := (Finset.mem_filter.1 hx2).2
    obtain ⟨_, _, q₃, hq₃, _, _, ⟨r₃, _, hr₃S⟩⟩ := (Finset.mem_filter.1 hx3).2
    exact wmCore_extract_cross_path W hmax hno (r₂.append r₃.reverse)
      (fun z hz => (mem_support_append_iff _ _ z).1 hz |>.elim
        (fun h => houtB.1 (hr₂S z h))
        (fun h => houtB.1 (hr₃S z (by simpa [Walk.support_reverse] using h))))
      (Or.inr (Or.inr ⟨hq₂, hq₃⟩))
  -- Helper proving boundary isolation for branch 1 of ANY maximal `WMCore`.
  have hbound_branch1 : ∀ {b₁ b₂ b₃ : V} (W' : WMCore G b₁ b₂ b₃),
      (∀ W'' : WMCore G b₁ b₂ b₃, W''.metric ≤ W'.metric) →
      ¬ HasCycleThree G b₁ b₂ b₃ →
      ∀ {x y : V}, x ∉ W'.B₁ ∧ x ∉ W'.B₂ →
      (∃ q ∈ W'.p₁.support, q ∉ W'.B₁ ∧ q ∉ W'.B₂ ∧
        HasPathIn G ((W'.B₁ ∪ W'.B₂ : Finset V) : Set V)ᶜ q x) →
      G.Adj x y →
      y ∈ W'.B₁ → y = W'.u₁ := by
    intro b₁ b₂ b₃ W' hmax' hno' x y hxnB ⟨q₀, hq₀p, hq₀nB1, hq₀nB2, ⟨r, _, hrS⟩⟩ hxy hyB1
    by_contra hyn
    obtain ⟨z, hzc, rq, hrq, hrqsub, hrqfirst⟩ :=
      first_hit_in_set r.reverse (W'.coreSet : Set V) (by simp only [Finset.mem_coe, WMCore.coreSet, Finset.mem_union, List.mem_toFinset]; exact Or.inl (Or.inl (Or.inr hq₀p)))
    have hrq_out : ∀ v ∈ rq.support, v ∉ W'.B₁ ∧ v ∉ W'.B₂ := fun v hv => by
      have := hrS v (by simpa [Walk.support_reverse] using hrqsub v hv)
      simpa [not_or] using this
    have hznB := hrq_out z (Walk.end_mem_support rq)
    have hzp : z ∈ W'.p₁.support ∨ z ∈ W'.p₂.support ∨ z ∈ W'.p₃.support := by
      simp only [Finset.mem_coe, WMCore.coreSet, Finset.mem_union, List.mem_toFinset] at hzc
      rcases hzc with (((h1 | h2) | h3) | h4) | h5
      · exact (hznB.1 h1).elim
      · exact (hznB.2 h2).elim
      · exact Or.inl h3
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr h5)
    have hzp1 : z ∈ W'.p₁.support := by
      rcases hzp with h1 | h2 | h3
      · exact h1
      · exact (wmCore_extract_cross_path W' hmax' hno' (r.takeUntil z (by
            simpa [Walk.support_reverse] using hrqsub z (Walk.end_mem_support rq)))
          (fun v hv => by simpa [not_or] using hrS v (Walk.support_takeUntil_subset_support _ _ hv))
          (Or.inl ⟨hq₀p, h2⟩)).elim
      · exact (wmCore_extract_cross_path W' hmax' hno' (r.takeUntil z (by
            simpa [Walk.support_reverse] using hrqsub z (Walk.end_mem_support rq)))
          (fun v hv => by simpa [not_or] using hrS v (Walk.support_takeUntil_subset_support _ _ hv))
          (Or.inr (Or.inl ⟨hq₀p, h3⟩))).elim
    let Q : G.Walk z y := rq.reverse.concat hxy
    have hy_nrq : y ∉ rq.support := fun hm => (hrq_out y hm).1 hyB1
    have hQ : Q.IsPath := by
      rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
      exact ⟨by rw [Walk.support_reverse]; exact List.nodup_reverse.2 hrq.support_nodup,
        List.nodup_singleton y, fun v hv w hw => by
          simp only [List.mem_singleton] at hw; subst w
          exact fun h => hy_nrq (h ▸ by simpa [Walk.support_reverse] using hv)⟩
    have hQint : ∀ v ∈ Q.support, v ∈ W'.coreSet → v = z ∨ v = y := fun v hv hvc => by
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with h1 | h2
      · exact Or.inl (hrqfirst v (by simpa [Walk.support_reverse] using h1) hvc)
      · exact Or.inr h2
    rcases (mem_support_append_iff _ _ z).1 ((Walk.take_spec W'.p₁ W'.ha₁).symm ▸ hzp1) with hpre | hsuf
    · by_cases hza : z = b₁
      · subst z
        exact hno' (wmCore_cycle_of_back_chord W' (Walk.start_mem_support _) hznB hyB1 hyn Q hQ hQint)
      · obtain ⟨W'', hlt⟩ := wmCore_grow_B1_of_single W' hpre hza hznB hyB1 hyn Q hQ hQint
        have := hmax' W''; omega
    · exact hno' (wmCore_cycle_of_back_chord W' hsuf hznB hyB1 hyn Q hQ hQint)
  -- Boundary isolation for `K₀₁, K₀₂, K₀₃`!
  have hbound0_1 : ∀ x ∈ K₀₁, ∀ y, G.Adj x y → y ∈ K₀₁ ∨ y = W.u₁ ∨ y = W.w₁ := by
    intro x hx y hxy
    obtain ⟨hxnB1, hxnB2, q₀, hq₀p, hq₀nB1, hq₀nB2, hpath⟩ := (Finset.mem_filter.1 hx).2
    by_cases hy1 : y ∈ W.B₁
    · exact Or.inr (Or.inl (hbound_branch1 W hmax hno ⟨hxnB1, hxnB2⟩ ⟨q₀, hq₀p, hq₀nB1, hq₀nB2, hpath⟩ hxy hy1))
    · by_cases hy2 : y ∈ W.B₂
      · exact Or.inr (Or.inr (hbound_branch1 W.swap
          (fun W' => by have := hmax W'.swap; simpa [WMCore.swap_metric] using this) hno
          ⟨hxnB2, hxnB1⟩
          ⟨q₀, by simpa [WMCore.swap, Walk.support_reverse] using hq₀p, hq₀nB2, hq₀nB1,
            hpath.mono (fun z hz => by simp only [WMCore.swap, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or]; exact (houtB.1 hz).symm)⟩
          hxy hy2))
      · left
        refine Finset.mem_filter.2 ⟨Finset.mem_univ y, hy1, hy2, q₀, hq₀p, hq₀nB1, hq₀nB2,
          hpath.trans (HasPathIn.of_adj hxy (houtB.2 ⟨hxnB1, hxnB2⟩) (houtB.2 ⟨hy1, hy2⟩))⟩
  have hbound0_2 : ∀ x ∈ K₀₂, ∀ y, G.Adj x y → y ∈ K₀₂ ∨ y = W.u₂ ∨ y = W.w₂ := by
    intro x hx y hxy
    obtain ⟨hxnB1, hxnB2, q₀, hq₀p, hq₀nB1, hq₀nB2, hpath⟩ := (Finset.mem_filter.1 hx).2
    by_cases hy1 : y ∈ W.B₁
    · exact Or.inr (Or.inl (hbound_branch1 W.perm12
        (fun W' => by have := hmax W'.perm12; simpa [WMCore.perm12_metric] using this)
        (fun hc => hno hc.perm12) ⟨hxnB1, hxnB2⟩ ⟨q₀, hq₀p, hq₀nB1, hq₀nB2, hpath⟩ hxy hy1))
    · by_cases hy2 : y ∈ W.B₂
      · exact Or.inr (Or.inr (hbound_branch1 W.perm12.swap
          (fun W' => by have := hmax W'.swap.perm12; simpa [WMCore.swap_metric, WMCore.perm12_metric] using this)
          (fun hc => hno hc.perm12) ⟨hxnB2, hxnB1⟩
          ⟨q₀, by simpa [WMCore.swap, WMCore.perm12, Walk.support_reverse] using hq₀p, hq₀nB2, hq₀nB1,
            hpath.mono (fun z hz => by simp only [WMCore.swap, WMCore.perm12, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or]; exact (houtB.1 hz).symm)⟩
          hxy hy2))
      · left
        refine Finset.mem_filter.2 ⟨Finset.mem_univ y, hy1, hy2, q₀, hq₀p, hq₀nB1, hq₀nB2,
          hpath.trans (HasPathIn.of_adj hxy (houtB.2 ⟨hxnB1, hxnB2⟩) (houtB.2 ⟨hy1, hy2⟩))⟩
  have hbound0_3 : ∀ x ∈ K₀₃, ∀ y, G.Adj x y → y ∈ K₀₃ ∨ y = W.u₃ ∨ y = W.w₃ := by
    intro x hx y hxy
    obtain ⟨hxnB1, hxnB2, q₀, hq₀p, hq₀nB1, hq₀nB2, hpath⟩ := (Finset.mem_filter.1 hx).2
    by_cases hy1 : y ∈ W.B₁
    · exact Or.inr (Or.inl (hbound_branch1 W.perm23.perm12
        (fun W' => by have := hmax W'.perm12.perm23; simpa [WMCore.perm12_metric, WMCore.perm23_metric] using this)
        (fun hc => hno hc.perm12.perm23) ⟨hxnB1, hxnB2⟩ ⟨q₀, hq₀p, hq₀nB1, hq₀nB2, hpath⟩ hxy hy1))
    · by_cases hy2 : y ∈ W.B₂
      · exact Or.inr (Or.inr (hbound_branch1 W.perm23.perm12.swap
          (fun W' => by have := hmax W'.swap.perm12.perm23; simpa [WMCore.swap_metric, WMCore.perm12_metric, WMCore.perm23_metric] using this)
          (fun hc => hno hc.perm12.perm23) ⟨hxnB2, hxnB1⟩
          ⟨q₀, by simpa [WMCore.swap, WMCore.perm12, WMCore.perm23, Walk.support_reverse] using hq₀p, hq₀nB2, hq₀nB1,
            hpath.mono (fun z hz => by simp only [WMCore.swap, WMCore.perm12, WMCore.perm23, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or]; exact (houtB.1 hz).symm)⟩
          hxy hy2))
      · left
        refine Finset.mem_filter.2 ⟨Finset.mem_univ y, hy1, hy2, q₀, hq₀p, hq₀nB1, hq₀nB2,
          hpath.trans (HasPathIn.of_adj hxy (houtB.2 ⟨hxnB1, hxnB2⟩) (houtB.2 ⟨hy1, hy2⟩))⟩
  -- For Type III (`3 ≤ B₁.card ∧ 3 ≤ B₂.card`), absorb any component of `(B₁ ∪ B₂)ᶜ` outside
  -- `K₀₁ ∪ K₀₂ ∪ K₀₃` into the unique `Kᵢ` whose endpoints `{uᵢ, wᵢ}` are its boundary!
  let abs1 : Finset V := if 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card then
    Finset.univ.filter fun x => x ∉ W.B₁ ∧ x ∉ W.B₂ ∧ x ∉ K₀₁ ∧ x ∉ K₀₂ ∧ x ∉ K₀₃ ∧
      ∀ y, (∃ z, HasPathIn G outB x z ∧ G.Adj z y) → y ∈ W.B₁ ∨ y ∈ W.B₂ → y = W.u₁ ∨ y = W.w₁
    else ∅
  let abs2 : Finset V := if 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card then
    Finset.univ.filter fun x => x ∉ W.B₁ ∧ x ∉ W.B₂ ∧ x ∉ K₀₁ ∧ x ∉ K₀₂ ∧ x ∉ K₀₃ ∧
      ∀ y, (∃ z, HasPathIn G outB x z ∧ G.Adj z y) → y ∈ W.B₁ ∨ y ∈ W.B₂ → y = W.u₂ ∨ y = W.w₂
    else ∅
  let abs3 : Finset V := if 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card then
    Finset.univ.filter fun x => x ∉ W.B₁ ∧ x ∉ W.B₂ ∧ x ∉ K₀₁ ∧ x ∉ K₀₂ ∧ x ∉ K₀₃ ∧
      ∀ y, (∃ z, HasPathIn G outB x z ∧ G.Adj z y) → y ∈ W.B₁ ∨ y ∈ W.B₂ → y = W.u₃ ∨ y = W.w₃
    else ∅
  have htype3_comp : 3 ≤ W.B₁.card → 3 ≤ W.B₂.card →
      ∀ x : V, x ∉ W.B₁ → x ∉ W.B₂ → x ∉ K₀₁ → x ∉ K₀₂ → x ∉ K₀₃ →
      x ∈ abs1 ∨ x ∈ abs2 ∨ x ∈ abs3 := by
    intro h31 h32 x hx1 hx2 hnk1 hnk2 hnk3
    have hB1_2c : IsTwoConnectedSet G W.B₁ ∧ W.u₁ ≠ W.u₂ ∧ W.u₁ ≠ W.u₃ ∧ W.u₂ ≠ W.u₃ := by
      rcases W.hB₁_shape with ⟨h1, _⟩ | h2; omega; exact h2
    have hB2_2c : IsTwoConnectedSet G W.B₂ ∧ W.w₁ ≠ W.w₂ ∧ W.w₁ ≠ W.w₃ ∧ W.w₂ ≠ W.w₃ := by
      rcases W.hB₂_shape with ⟨h1, _⟩ | h2; omega; exact h2
    -- Any two distinct vertices `b₁, b₂ ∈ B₁ ∪ B₂` reached from `x` in `outB` give a path
    -- `Q : b₁ → b₂` internally disjoint from `W.coreSet`!
    have no_reach_K : ∀ z, HasPathIn G outB x z → z ∉ K₀₁ ∧ z ∉ K₀₂ ∧ z ∉ K₀₃ := fun z hxz => by
      have hznB : z ∉ W.B₁ ∧ z ∉ W.B₂ := by
        rcases hxz with ⟨p, _, hpS⟩; exact houtB.1 (hpS z (Walk.end_mem_support p))
      refine ⟨fun h => hnk1 ?_, fun h => hnk2 ?_, fun h => hnk3 ?_⟩
      · obtain ⟨_, _, q, hqp, hq1, hq2, hqx⟩ := (Finset.mem_filter.1 h).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hx1, hx2, q, hqp, hq1, hq2, hqx.trans hxz.symm⟩
      · obtain ⟨_, _, q, hqp, hq1, hq2, hqx⟩ := (Finset.mem_filter.1 h).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hx1, hx2, q, hqp, hq1, hq2, hqx.trans hxz.symm⟩
      · obtain ⟨_, _, q, hqp, hq1, hq2, hqx⟩ := (Finset.mem_filter.1 h).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hx1, hx2, q, hqp, hq1, hq2, hqx.trans hxz.symm⟩
    have not_core_of_reach : ∀ z, HasPathIn G outB x z → z ∉ W.coreSet := fun z hxz hzc => by
      have hznB : z ∉ W.B₁ ∧ z ∉ W.B₂ := by
        rcases hxz with ⟨p, _, hpS⟩; exact houtB.1 (hpS z (Walk.end_mem_support p))
      have ⟨hn1, hn2, hn3⟩ := no_reach_K z hxz
      simp only [WMCore.coreSet, Finset.mem_union, List.mem_toFinset] at hzc
      rcases hzc with (((h1 | h2) | h3) | h4) | h5
      · exact hznB.1 h1
      · exact hznB.2 h2
      · exact hn1 (Finset.mem_filter.2 ⟨Finset.mem_univ z, hznB.1, hznB.2, z, h3, hznB.1, hznB.2, HasPathIn.refl (houtB.2 hznB)⟩)
      · exact hn2 (Finset.mem_filter.2 ⟨Finset.mem_univ z, hznB.1, hznB.2, z, h4, hznB.1, hznB.2, HasPathIn.refl (houtB.2 hznB)⟩)
      · exact hn3 (Finset.mem_filter.2 ⟨Finset.mem_univ z, hznB.1, hznB.2, z, h5, hznB.1, hznB.2, HasPathIn.refl (houtB.2 hznB)⟩)
    -- Two-path extraction from `x` to `B₁ ∪ B₂`!
    let U : Finset V := W.B₁ ∪ W.B₂
    have hxU : x ∉ U := by simp [U, hx1, hx2]
    have hU2 : 2 ≤ U.card := by
      rw [Finset.card_union_of_disjoint W.hB12]; omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12, q₁, q₂, hq₁, hq₂, _, _, hq₁U, hq₂U, hq12⟩ :=
      menger_two_paths_to_set ((isTwoConnected_iff_isTwoConnectedSet_univ G).1 h2)
        (Finset.mem_univ x) (Finset.subset_univ U) hxU hU2
    -- Prove `hpair` directly for ANY two distinct `y₁, y₂ ∈ U` reachable from `x` via `outB`!
    have hpair : ∀ y₁ y₂ : V, y₁ ≠ y₂ → (y₁ ∈ W.B₁ ∨ y₁ ∈ W.B₂) → (y₂ ∈ W.B₁ ∨ y₂ ∈ W.B₂) →
        (∃ z₁, HasPathIn G outB x z₁ ∧ G.Adj z₁ y₁) →
        (∃ z₂, HasPathIn G outB x z₂ ∧ G.Adj z₂ y₂) →
        (y₁ = W.u₁ ∧ y₂ = W.w₁) ∨ (y₁ = W.w₁ ∧ y₂ = W.u₁) ∨
        (y₁ = W.u₂ ∧ y₂ = W.w₂) ∨ (y₁ = W.w₂ ∧ y₂ = W.u₂) ∨
        (y₁ = W.u₃ ∧ y₂ = W.w₃) ∨ (y₁ = W.w₃ ∧ y₂ = W.u₃) := by
      intro y₁ y₂ hne hy1 hy2 ⟨z₁, hz₁, hz₁y₁⟩ ⟨z₂, hz₂, hz₂y₂⟩
      obtain ⟨r, hr, hrS⟩ := hz₁.symm.trans hz₂
      let Q : G.Walk y₁ y₂ := (Walk.cons hz₁y₁.symm r).concat hz₂y₂
      have hy1_nr : y₁ ∉ r.support := fun hm => hy1.elim (houtB.1 (hrS y₁ hm)).1 (houtB.1 (hrS y₁ hm)).2
      have hy2_nr : y₂ ∉ r.support := fun hm => hy2.elim (houtB.1 (hrS y₂ hm)).1 (houtB.1 (hrS y₂ hm)).2
      have hr_p : (Walk.cons hz₁y₁.symm r).IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]; exact ⟨hy1_nr, hr.support_nodup⟩
      have hQ : Q.IsPath := by
        rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
        refine ⟨hr_p.support_nodup, List.nodup_singleton y₂, fun v hv w hw => ?_⟩
        simp only [List.mem_singleton] at hw; subst w
        intro hvw; subst v
        simp only [Walk.support_cons, List.mem_cons] at hv
        exact hv.elim (fun h => hne h.symm) hy2_nr
      have hQint : ∀ v ∈ Q.support, v ∈ W.coreSet → v = y₁ ∨ v = y₂ := fun v hv hvc => by
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
        rcases hv with h1 | h2
        · simp only [Walk.support_cons, List.mem_cons] at h1
          rcases h1 with rfl | hvr
          · exact Or.inl rfl
          · exact (not_core_of_reach v (hz₁.trans (HasPathIn.of_walk (r.takeUntil v hvr) (fun w hw =>
              hrS w (Walk.support_takeUntil_subset_support _ _ hw)))) hvc).elim
        · exact Or.inr h2
      rcases hy1 with h1B1 | h1B2 <;> rcases hy2 with h2B1 | h2B2
      · exfalso
        have hB₁'_2c : IsTwoConnectedSet G (W.B₁ ∪ Q.support.toFinset) :=
          ear_preserves_isTwoConnectedSet hB1_2c.1 h1B1 h2B1 hne Q hQ
            (fun v hv hvB => hQint v hv (by simp [WMCore.coreSet, hvB]))
        have hQ_nB2 : ∀ v ∈ Q.support, v ∉ W.B₂ := fun v hv hvB => by
          rcases hQint v hv (by simp [WMCore.coreSet, hvB]) with hv_e | hv_e <;> subst v
          · exact Finset.disjoint_left.1 W.hB12 h1B1 hvB
          · exact Finset.disjoint_left.1 W.hB12 h2B1 hvB
        have hQ_np : ∀ v ∈ Q.support, v ∈ W.p₁.support ∨ v ∈ W.p₂.support ∨ v ∈ W.p₃.support →
            v = y₁ ∨ v = y₂ := fun v hv hp => by
          rcases hp with h | h | h <;> exact hQint v hv (by simp [WMCore.coreSet, h])
        let W' : WMCore G a b c := {
          B₁ := W.B₁ ∪ Q.support.toFinset, B₂ := W.B₂
          u₁ := W.u₁, u₂ := W.u₂, u₃ := W.u₃
          w₁ := W.w₁, w₂ := W.w₂, w₃ := W.w₃
          p₁ := W.p₁, p₂ := W.p₂, p₃ := W.p₃
          hB₁_ne := ⟨W.u₁, Finset.mem_union_left _ W.hu₁⟩, hB₂_ne := W.hB₂_ne
          hB12 := Finset.disjoint_left.2 fun v hv1 hv2 => (Finset.mem_union.1 hv1).elim
            (fun h => Finset.disjoint_left.1 W.hB12 h hv2)
            (fun h => hQ_nB2 v (List.mem_toFinset.1 h) hv2)
          hu₁ := Finset.mem_union_left _ W.hu₁, hu₂ := Finset.mem_union_left _ W.hu₂
          hu₃ := Finset.mem_union_left _ W.hu₃
          hw₁ := W.hw₁, hw₂ := W.hw₂, hw₃ := W.hw₃
          hB₁_shape := Or.inr ⟨hB₁'_2c, hB1_2c.2⟩, hB₂_shape := W.hB₂_shape
          hp₁ := W.hp₁, hp₂ := W.hp₂, hp₃ := W.hp₃
          ha₁ := W.ha₁, ha₂ := W.ha₂, ha₃ := W.ha₃
          ha₁_out := ⟨fun h => (Finset.mem_union.1 h).elim W.ha₁_out.1 (fun he => by
            rcases hQint a (List.mem_toFinset.1 he) (by simp [WMCore.coreSet, W.ha₁]) with rfl | rfl
            · exact W.ha₁_out.1 h1B1
            · exact W.ha₁_out.1 h2B1), W.ha₁_out.2⟩
          ha₂_out := ⟨fun h => (Finset.mem_union.1 h).elim W.ha₂_out.1 (fun he => by
            rcases hQint b (List.mem_toFinset.1 he) (by simp [WMCore.coreSet, W.ha₂]) with rfl | rfl
            · exact W.ha₂_out.1 h1B1
            · exact W.ha₂_out.1 h2B1), W.ha₂_out.2⟩
          ha₃_out := ⟨fun h => (Finset.mem_union.1 h).elim W.ha₃_out.1 (fun he => by
            rcases hQint c (List.mem_toFinset.1 he) (by simp [WMCore.coreSet, W.ha₃]) with rfl | rfl
            · exact W.ha₃_out.1 h1B1
            · exact W.ha₃_out.1 h2B1), W.ha₃_out.2⟩
          hp₁_B₁ := fun v hv hb => (Finset.mem_union.1 hb).elim (W.hp₁_B₁ v hv) (fun he => by
            rcases hQ_np v (List.mem_toFinset.1 he) (Or.inl hv) with hv_e | hv_e <;> subst v
            · exact W.hp₁_B₁ y₁ hv h1B1
            · exact W.hp₁_B₁ y₂ hv h2B1)
          hp₁_B₂ := W.hp₁_B₂
          hp₂_B₁ := fun v hv hb => (Finset.mem_union.1 hb).elim (W.hp₂_B₁ v hv) (fun he => by
            rcases hQ_np v (List.mem_toFinset.1 he) (Or.inr (Or.inl hv)) with hv_e | hv_e <;> subst v
            · exact W.hp₂_B₁ y₁ hv h1B1
            · exact W.hp₂_B₁ y₂ hv h2B1)
          hp₂_B₂ := W.hp₂_B₂
          hp₃_B₁ := fun v hv hb => (Finset.mem_union.1 hb).elim (W.hp₃_B₁ v hv) (fun he => by
            rcases hQ_np v (List.mem_toFinset.1 he) (Or.inr (Or.inr hv)) with hv_e | hv_e <;> subst v
            · exact W.hp₃_B₁ y₁ hv h1B1
            · exact W.hp₃_B₁ y₂ hv h2B1)
          hp₃_B₂ := W.hp₃_B₂
          h12 := fun v hv1 hv2 => (W.h12 v hv1 hv2).imp (Finset.mem_union_left _) id
          h13 := fun v hv1 hv3 => (W.h13 v hv1 hv3).imp (Finset.mem_union_left _) id
          h23 := fun v hv2 hv3 => (W.h23 v hv2 hv3).imp (Finset.mem_union_left _) id
        }
        have hz1_inQ : z₁ ∈ Q.support := by
          rw [Walk.support_concat, List.mem_append]; left
          exact List.mem_cons_of_mem y₁ (Walk.start_mem_support r)
        have hlt : W.B₁.card < (W.B₁ ∪ Q.support.toFinset).card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun heq =>
            (houtB.1 (by rcases hz₁ with ⟨p, _, hpS⟩; exact hpS z₁ (Walk.end_mem_support p))).1
              (heq ▸ Finset.mem_union_right _ (List.mem_toFinset.2 hz1_inQ))⟩)
        have hm : W'.metric ≤ W.metric := hmax W'
        have hW'm : W'.metric = (if 3 ≤ (W.B₁ ∪ Q.support.toFinset).card then 2 * Fintype.card V else 0) +
            (if 3 ≤ W.B₂.card then 2 * Fintype.card V else 0) + (W.B₁ ∪ Q.support.toFinset).card + W.B₂.card := rfl
        have hWm : W.metric = (if 3 ≤ W.B₁.card then 2 * Fintype.card V else 0) +
            (if 3 ≤ W.B₂.card then 2 * Fintype.card V else 0) + W.B₁.card + W.B₂.card := rfl
        have : W'.metric > W.metric := by rw [hW'm, hWm]; split_ifs <;> omega
        omega
      · by_contra hbad
        exact hno (wmCore_cycle_of_B1_B2_path W h31 h32 h1B1 h2B2 (fun hc => by
          rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact hbad (Or.inl ⟨e1, e2⟩)
          · exact hbad (Or.inr (Or.inr (Or.inl ⟨e1, e2⟩)))
          · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e1, e2⟩)))))) Q hQ hQint)
      · by_contra hbad
        exact hno (wmCore_cycle_of_B1_B2_path W h31 h32 h2B1 h1B2 (fun hc => by
          rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact hbad (Or.inr (Or.inl ⟨e2, e1⟩))
          · exact hbad (Or.inr (Or.inr (Or.inr (Or.inl ⟨e2, e1⟩))))
          · exact hbad (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e2, e1⟩)))))) Q.reverse hQ.reverse
          (fun v hv hvc => (hQint v (by simpa [Walk.support_reverse] using hv) hvc).symm))
      · exfalso
        have hB₂'_2c : IsTwoConnectedSet G (W.B₂ ∪ Q.support.toFinset) :=
          ear_preserves_isTwoConnectedSet hB2_2c.1 h1B2 h2B2 hne Q hQ
            (fun v hv hvB => hQint v hv (by simp [WMCore.coreSet, hvB]))
        have hQ_nB1 : ∀ v ∈ Q.support, v ∉ W.B₁ := fun v hv hvB => by
          rcases hQint v hv (by simp [WMCore.coreSet, hvB]) with hv_e | hv_e <;> subst v
          · exact Finset.disjoint_left.1 W.hB12 hvB h1B2
          · exact Finset.disjoint_left.1 W.hB12 hvB h2B2
        have hQ_np : ∀ v ∈ Q.support, v ∈ W.p₁.support ∨ v ∈ W.p₂.support ∨ v ∈ W.p₃.support →
            v = y₁ ∨ v = y₂ := fun v hv hp => by
          rcases hp with h | h | h <;> exact hQint v hv (by simp [WMCore.coreSet, h])
        let W' : WMCore G a b c := {
          B₁ := W.B₁, B₂ := W.B₂ ∪ Q.support.toFinset
          u₁ := W.u₁, u₂ := W.u₂, u₃ := W.u₃
          w₁ := W.w₁, w₂ := W.w₂, w₃ := W.w₃
          p₁ := W.p₁, p₂ := W.p₂, p₃ := W.p₃
          hB₁_ne := W.hB₁_ne, hB₂_ne := ⟨W.w₁, Finset.mem_union_left _ W.hw₁⟩
          hB12 := Finset.disjoint_left.2 fun v hv1 hv2 => (Finset.mem_union.1 hv2).elim
            (fun h => Finset.disjoint_left.1 W.hB12 hv1 h)
            (fun h => hQ_nB1 v (List.mem_toFinset.1 h) hv1)
          hu₁ := W.hu₁, hu₂ := W.hu₂, hu₃ := W.hu₃
          hw₁ := Finset.mem_union_left _ W.hw₁, hw₂ := Finset.mem_union_left _ W.hw₂
          hw₃ := Finset.mem_union_left _ W.hw₃
          hB₁_shape := W.hB₁_shape, hB₂_shape := Or.inr ⟨hB₂'_2c, hB2_2c.2⟩
          hp₁ := W.hp₁, hp₂ := W.hp₂, hp₃ := W.hp₃
          ha₁ := W.ha₁, ha₂ := W.ha₂, ha₃ := W.ha₃
          ha₁_out := ⟨W.ha₁_out.1, fun h => (Finset.mem_union.1 h).elim W.ha₁_out.2 (fun he => by
            rcases hQint a (List.mem_toFinset.1 he) (by simp [WMCore.coreSet, W.ha₁]) with rfl | rfl
            · exact W.ha₁_out.2 h1B2
            · exact W.ha₁_out.2 h2B2)⟩
          ha₂_out := ⟨W.ha₂_out.1, fun h => (Finset.mem_union.1 h).elim W.ha₂_out.2 (fun he => by
            rcases hQint b (List.mem_toFinset.1 he) (by simp [WMCore.coreSet, W.ha₂]) with rfl | rfl
            · exact W.ha₂_out.2 h1B2
            · exact W.ha₂_out.2 h2B2)⟩
          ha₃_out := ⟨W.ha₃_out.1, fun h => (Finset.mem_union.1 h).elim W.ha₃_out.2 (fun he => by
            rcases hQint c (List.mem_toFinset.1 he) (by simp [WMCore.coreSet, W.ha₃]) with rfl | rfl
            · exact W.ha₃_out.2 h1B2
            · exact W.ha₃_out.2 h2B2)⟩
          hp₁_B₁ := W.hp₁_B₁
          hp₁_B₂ := fun v hv hb => (Finset.mem_union.1 hb).elim (W.hp₁_B₂ v hv) (fun he => by
            rcases hQ_np v (List.mem_toFinset.1 he) (Or.inl hv) with hv_e | hv_e <;> subst v
            · exact W.hp₁_B₂ y₁ hv h1B2
            · exact W.hp₁_B₂ y₂ hv h2B2)
          hp₂_B₁ := W.hp₂_B₁
          hp₂_B₂ := fun v hv hb => (Finset.mem_union.1 hb).elim (W.hp₂_B₂ v hv) (fun he => by
            rcases hQ_np v (List.mem_toFinset.1 he) (Or.inr (Or.inl hv)) with hv_e | hv_e <;> subst v
            · exact W.hp₂_B₂ y₁ hv h1B2
            · exact W.hp₂_B₂ y₂ hv h2B2)
          hp₃_B₁ := W.hp₃_B₁
          hp₃_B₂ := fun v hv hb => (Finset.mem_union.1 hb).elim (W.hp₃_B₂ v hv) (fun he => by
            rcases hQ_np v (List.mem_toFinset.1 he) (Or.inr (Or.inr hv)) with hv_e | hv_e <;> subst v
            · exact W.hp₃_B₂ y₁ hv h1B2
            · exact W.hp₃_B₂ y₂ hv h2B2)
          h12 := fun v hv1 hv2 => (W.h12 v hv1 hv2).imp id (Finset.mem_union_left _)
          h13 := fun v hv1 hv3 => (W.h13 v hv1 hv3).imp id (Finset.mem_union_left _)
          h23 := fun v hv2 hv3 => (W.h23 v hv2 hv3).imp id (Finset.mem_union_left _)
        }
        have hz1_inQ : z₁ ∈ Q.support := by
          rw [Walk.support_concat, List.mem_append]; left
          exact List.mem_cons_of_mem y₁ (Walk.start_mem_support r)
        have hlt : W.B₂.card < (W.B₂ ∪ Q.support.toFinset).card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun heq =>
            (houtB.1 (by rcases hz₁ with ⟨p, _, hpS⟩; exact hpS z₁ (Walk.end_mem_support p))).2
              (heq ▸ Finset.mem_union_right _ (List.mem_toFinset.2 hz1_inQ))⟩)
        have hm : W'.metric ≤ W.metric := hmax W'
        have hW'm : W'.metric = (if 3 ≤ W.B₁.card then 2 * Fintype.card V else 0) +
            (if 3 ≤ (W.B₂ ∪ Q.support.toFinset).card then 2 * Fintype.card V else 0) + W.B₁.card + (W.B₂ ∪ Q.support.toFinset).card := rfl
        have hWm : W.metric = (if 3 ≤ W.B₁.card then 2 * Fintype.card V else 0) +
            (if 3 ≤ W.B₂.card then 2 * Fintype.card V else 0) + W.B₁.card + W.B₂.card := rfl
        have : W'.metric > W.metric := by rw [hW'm, hWm]; split_ifs <;> omega
        omega
    -- Extract the two distinct boundary vertices `b₁, b₂ ∈ U` with neighbors in `x`'s component!
    have extract_nb : ∀ {b : V} (q : G.Walk x b), q.IsPath → b ∈ U →
        (∀ z ∈ q.support, z ∈ U → z = b) →
        ∃ z, HasPathIn G outB x z ∧ G.Adj z b := by
      intro b q hq hb hqU
      cases hr : q.reverse with
      | nil => exact (hxU hb).elim
      | @cons _ z _ hbz rest =>
        have hz_q : z ∈ q.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hr]; simp
        have hzb : z ≠ b := (G.ne_of_adj hbz).symm
        have hz_nU : z ∉ U := fun hm => hzb (hqU z hz_q hm)
        have hpre_out : ∀ v ∈ (q.takeUntil z hz_q).support, v ∈ outB := fun v hv => by
          have hvq := Walk.support_takeUntil_subset_support _ _ hv
          have hvb : v ≠ b := (takeUntil_dropUntil_order hq (Walk.end_mem_support q) hz_q).2.2.2 hzb |> fun h =>
            fun heq => h (heq ▸ hv)
          exact houtB.2 (by
            by_contra hc
            exact hvb (hqU v hvq (by simp only [U, Finset.mem_union]; tauto)))
        exact ⟨z, HasPathIn.of_walk (q.takeUntil z hz_q) hpre_out, hbz.symm⟩
    obtain ⟨z₁, hz₁, hz₁b₁⟩ := extract_nb q₁ hq₁ hb₁ hq₁U
    obtain ⟨z₂, hz₂, hz₂b₂⟩ := extract_nb q₂ hq₂ hb₂ hq₂U
    have hb1_in : b₁ ∈ W.B₁ ∨ b₁ ∈ W.B₂ := Finset.mem_union.1 hb₁
    have hb2_in : b₂ ∈ W.B₁ ∨ b₂ ∈ W.B₂ := Finset.mem_union.1 hb₂
    have hcase := hpair b₁ b₂ hb12 hb1_in hb2_in ⟨z₁, hz₁, hz₁b₁⟩ ⟨z₂, hz₂, hz₂b₂⟩
    have h_univ_b : ∀ {u₀ w₀ : V},
        (∀ y₁ y₂, y₁ ≠ y₂ → (y₁ ∈ W.B₁ ∨ y₁ ∈ W.B₂) → (y₂ ∈ W.B₁ ∨ y₂ ∈ W.B₂) →
          (∃ z, HasPathIn G outB x z ∧ G.Adj z y₁) → (∃ z, HasPathIn G outB x z ∧ G.Adj z y₂) →
          (y₁ = W.u₁ ∧ y₂ = W.w₁) ∨ (y₁ = W.w₁ ∧ y₂ = W.u₁) ∨
          (y₁ = W.u₂ ∧ y₂ = W.w₂) ∨ (y₁ = W.w₂ ∧ y₂ = W.u₂) ∨
          (y₁ = W.u₃ ∧ y₂ = W.w₃) ∨ (y₁ = W.w₃ ∧ y₂ = W.u₃)) →
        b₁ = u₀ → b₂ = w₀ →
        (u₀ = W.u₁ ∧ w₀ = W.w₁ ∨ u₀ = W.u₂ ∧ w₀ = W.w₂ ∨ u₀ = W.u₃ ∧ w₀ = W.w₃) →
        ∀ y, (∃ z, HasPathIn G outB x z ∧ G.Adj z y) → y ∈ W.B₁ ∨ y ∈ W.B₂ → y = u₀ ∨ y = w₀ := by
      intro u₀ w₀ hp' hb1e hb2e huw y hy hyB
      by_cases hyb1 : y = b₁; · exact Or.inl (hyb1.trans hb1e)
      have := hp' b₁ y (Ne.symm hyb1) hb1_in hyB ⟨z₁, hz₁, hz₁b₁⟩ hy
      rw [hb1e] at this
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases this with ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inr rfl
        · exact (Finset.disjoint_left.1 W.hB12 W.hu₁ (h ▸ W.hw₁)).elim
        · exact (hB1_2c.2.1 h).elim
        · exact (Finset.disjoint_left.1 W.hB12 W.hu₁ (h ▸ W.hw₂)).elim
        · exact (hB1_2c.2.2.1 h).elim
        · exact (Finset.disjoint_left.1 W.hB12 W.hu₁ (h ▸ W.hw₃)).elim
      · rcases this with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact (hB1_2c.2.1 h.symm).elim
        · exact (Finset.disjoint_left.1 W.hB12 W.hu₂ (h ▸ W.hw₁)).elim
        · exact Or.inr rfl
        · exact (Finset.disjoint_left.1 W.hB12 W.hu₂ (h ▸ W.hw₂)).elim
        · exact (hB1_2c.2.2.2 h).elim
        · exact (Finset.disjoint_left.1 W.hB12 W.hu₂ (h ▸ W.hw₃)).elim
      · rcases this with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
        · exact (hB1_2c.2.2.1 h.symm).elim
        · exact (Finset.disjoint_left.1 W.hB12 W.hu₃ (h ▸ W.hw₁)).elim
        · exact (hB1_2c.2.2.2 h.symm).elim
        · exact (Finset.disjoint_left.1 W.hB12 W.hu₃ (h ▸ W.hw₂)).elim
        · exact Or.inr rfl
        · exact (Finset.disjoint_left.1 W.hB12 W.hu₃ (h ▸ W.hw₃)).elim
    have h_univ_bw : ∀ {u₀ w₀ : V},
        b₁ = w₀ → b₂ = u₀ →
        (u₀ = W.u₁ ∧ w₀ = W.w₁ ∨ u₀ = W.u₂ ∧ w₀ = W.w₂ ∨ u₀ = W.u₃ ∧ w₀ = W.w₃) →
        ∀ y, (∃ z, HasPathIn G outB x z ∧ G.Adj z y) → y ∈ W.B₁ ∨ y ∈ W.B₂ → y = u₀ ∨ y = w₀ := by
      intro u₀ w₀ hb1e hb2e huw y hy hyB
      by_cases hyb1 : y = b₁; · exact Or.inr (hyb1.trans hb1e)
      have := hpair b₁ y (Ne.symm hyb1) hb1_in hyB ⟨z₁, hz₁, hz₁b₁⟩ hy
      rw [hb1e] at this
      rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases this with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₁) W.hw₁).elim
        · exact Or.inl rfl
        · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₂) W.hw₁).elim
        · exact (hB2_2c.2.1 h).elim
        · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₃) W.hw₁).elim
        · exact (hB2_2c.2.2.1 h).elim
      · rcases this with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₁) W.hw₂).elim
        · exact (hB2_2c.2.1 h.symm).elim
        · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₂) W.hw₂).elim
        · exact Or.inl rfl
        · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₃) W.hw₂).elim
        · exact (hB2_2c.2.2.2 h).elim
      · rcases this with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
        · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₁) W.hw₃).elim
        · exact (hB2_2c.2.2.1 h.symm).elim
        · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₂) W.hw₃).elim
        · exact (hB2_2c.2.2.2 h.symm).elim
        · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₃) W.hw₃).elim
        · exact Or.inl rfl
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; simp only [abs1, h31, h32, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx1, hx2, hnk1, hnk2, hnk3, h_univ_b hpair e1 e2 (Or.inl ⟨rfl, rfl⟩)⟩
    · left; simp only [abs1, h31, h32, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx1, hx2, hnk1, hnk2, hnk3, h_univ_bw e1 e2 (Or.inl ⟨rfl, rfl⟩)⟩
    · right; left; simp only [abs2, h31, h32, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx1, hx2, hnk1, hnk2, hnk3, h_univ_b hpair e1 e2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · right; left; simp only [abs2, h31, h32, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx1, hx2, hnk1, hnk2, hnk3, h_univ_bw e1 e2 (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · right; right; simp only [abs3, h31, h32, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx1, hx2, hnk1, hnk2, hnk3, h_univ_b hpair e1 e2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · right; right; simp only [abs3, h31, h32, and_self, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx1, hx2, hnk1, hnk2, hnk3, h_univ_bw e1 e2 (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  let K₁ : Finset V := K₀₁ ∪ abs1
  let K₂ : Finset V := K₀₂ ∪ abs2
  let K₃ : Finset V := K₀₃ ∪ abs3
  -- Prove pairwise disjointness of `abs1, abs2, abs3` (in Type III, a component outside `K₀ᵢ` hits at least 2 distinct vertices of `B₁ ∪ B₂`, so cannot be contained in `{uᵢ, wᵢ} ∩ {uⱼ, wⱼ} = ∅`!).
  have habs_disj : ∀ {i j : Fin 3} (h31 : 3 ≤ W.B₁.card) (h32 : 3 ≤ W.B₂.card),
      ∀ x, x ∉ W.B₁ → x ∉ W.B₂ →
      ∀ (uᵢ wᵢ uⱼ wⱼ : V), (uᵢ ≠ uⱼ ∧ wᵢ ≠ wⱼ ∧ uᵢ ≠ wⱼ ∧ wᵢ ≠ uⱼ) →
      (∀ y, (∃ z, HasPathIn G outB x z ∧ G.Adj z y) → y ∈ W.B₁ ∨ y ∈ W.B₂ → y = uᵢ ∨ y = wᵢ) →
      (∀ y, (∃ z, HasPathIn G outB x z ∧ G.Adj z y) → y ∈ W.B₁ ∨ y ∈ W.B₂ → y = uⱼ ∨ y = wⱼ) →
      False := by
    intro i j _ _ x hx1 hx2 uᵢ wᵢ uⱼ wⱼ ⟨hu, hw, huw, hwu⟩ hbi hbj
    let U : Finset V := W.B₁ ∪ W.B₂
    have hU2 : 2 ≤ U.card := by rw [Finset.card_union_of_disjoint W.hB12]; omega
    obtain ⟨b₁, hb₁, _, _, _, q₁, _, hq₁, _, _, _, hq₁U, _, _⟩ :=
      menger_two_paths_to_set ((isTwoConnected_iff_isTwoConnectedSet_univ G).1 h2)
        (Finset.mem_univ x) (Finset.subset_univ U) (by simp [U, hx1, hx2]) hU2
    cases hr : q₁.reverse with
    | nil => simp [U, hx1, hx2] at hb₁
    | @cons _ z _ hbz _ =>
      have hz_q : z ∈ q₁.support := by rw [← List.mem_reverse, ← Walk.support_reverse, hr]; simp
      have hzb : z ≠ b₁ := (G.ne_of_adj hbz).symm
      have hpre : HasPathIn G outB x z := HasPathIn.of_walk (q₁.takeUntil z hz_q) (fun v hv => by
        have hvq := Walk.support_takeUntil_subset_support _ _ hv
        have hvb : v ≠ b₁ := fun heq => (takeUntil_dropUntil_order hq₁ (Walk.end_mem_support q₁) hz_q).2.2.2 hzb (heq ▸ hv)
        exact houtB.2 (by by_contra hc; exact hvb (hq₁U v hvq (by simp only [U, Finset.mem_union]; tauto))))
      have h1 := hbi b₁ ⟨z, hpre, hbz.symm⟩ (Finset.mem_union.1 hb₁)
      have h2 := hbj b₁ ⟨z, hpre, hbz.symm⟩ (Finset.mem_union.1 hb₁)
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact hu rfl
      · exact huw rfl
      · exact hwu rfl
      · exact hw rfl
  have habs_step : ∀ {u₀ w₀ : V} (x y : V),
      (3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card) →
      (x ∉ W.B₁ ∧ x ∉ W.B₂ ∧ x ∉ K₀₁ ∧ x ∉ K₀₂ ∧ x ∉ K₀₃ ∧
        ∀ t, (∃ z, HasPathIn G outB x z ∧ G.Adj z t) → t ∈ W.B₁ ∨ t ∈ W.B₂ → t = u₀ ∨ t = w₀) →
      G.Adj x y →
      ((y ∉ W.B₁ ∧ y ∉ W.B₂ ∧ y ∉ K₀₁ ∧ y ∉ K₀₂ ∧ y ∉ K₀₃ ∧
        ∀ t, (∃ z, HasPathIn G outB y z ∧ G.Adj z t) → t ∈ W.B₁ ∨ t ∈ W.B₂ → t = u₀ ∨ t = w₀) ∨
        y = u₀ ∨ y = w₀) := by
    intro u₀ w₀ x y _ ⟨hx1, hx2, hnk1, hnk2, hnk3, hb⟩ hxy
    by_cases hyB : y ∈ W.B₁ ∨ y ∈ W.B₂
    · exact Or.inr (hb y ⟨x, HasPathIn.refl (houtB.2 ⟨hx1, hx2⟩), hxy⟩ hyB)
    · push Not at hyB; left
      have hstep : HasPathIn G outB x y := HasPathIn.of_adj hxy (houtB.2 ⟨hx1, hx2⟩) (houtB.2 hyB)
      refine ⟨hyB.1, hyB.2, fun h => hnk1 ?_, fun h => hnk2 ?_, fun h => hnk3 ?_,
        fun t ⟨z, hz, hzt⟩ htB => hb t ⟨z, hstep.trans hz, hzt⟩ htB⟩
      · obtain ⟨_, _, q, hqp, h1, h2, hqy⟩ := (Finset.mem_filter.1 h).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hx1, hx2, q, hqp, h1, h2, hqy.trans hstep.symm⟩
      · obtain ⟨_, _, q, hqp, h1, h2, hqy⟩ := (Finset.mem_filter.1 h).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hx1, hx2, q, hqp, h1, h2, hqy.trans hstep.symm⟩
      · obtain ⟨_, _, q, hqp, h1, h2, hqy⟩ := (Finset.mem_filter.1 h).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ x, hx1, hx2, q, hqp, h1, h2, hqy.trans hstep.symm⟩
  have hB1_dist : 3 ≤ W.B₁.card → W.u₁ ≠ W.u₂ ∧ W.u₁ ≠ W.u₃ ∧ W.u₂ ≠ W.u₃ := fun h3 => by
    rcases W.hB₁_shape with ⟨h1, _⟩ | ⟨_, h⟩; omega; exact h
  have hB2_dist : 3 ≤ W.B₂.card → W.w₁ ≠ W.w₂ ∧ W.w₁ ≠ W.w₃ ∧ W.w₂ ≠ W.w₃ := fun h3 => by
    rcases W.hB₂_shape with ⟨h1, _⟩ | ⟨_, h⟩; omega; exact h
  refine ⟨{
    B₁ := W.B₁, B₂ := W.B₂, K₁ := K₁, K₂ := K₂, K₃ := K₃
    u₁ := W.u₁, u₂ := W.u₂, u₃ := W.u₃, w₁ := W.w₁, w₂ := W.w₂, w₃ := W.w₃
    p₁ := W.p₁, p₂ := W.p₂, p₃ := W.p₃
    hB₁_ne := W.hB₁_ne, hB₂_ne := W.hB₂_ne, hB12 := W.hB12
    hK₁_a := Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ a, W.ha₁_out.1, W.ha₁_out.2,
      a, W.ha₁, W.ha₁_out.1, W.ha₁_out.2, HasPathIn.refl (houtB.2 W.ha₁_out)⟩)
    hK₂_b := Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ b, W.ha₂_out.1, W.ha₂_out.2,
      b, W.ha₂, W.ha₂_out.1, W.ha₂_out.2, HasPathIn.refl (houtB.2 W.ha₂_out)⟩)
    hK₃_c := Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ c, W.ha₃_out.1, W.ha₃_out.2,
      c, W.ha₃, W.ha₃_out.1, W.ha₃_out.2, HasPathIn.refl (houtB.2 W.ha₃_out)⟩)
    hK12 := Finset.disjoint_left.2 fun x hx1 hx2 => by
      rcases Finset.mem_union.1 hx1 with h1 | h1 <;> rcases Finset.mem_union.1 hx2 with h2 | h2
      · exact Finset.disjoint_left.1 hdisj12 h1 h2
      · by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs2] at h2; rw [ite_eq_left h3, Finset.mem_filter] at h2; exact h2.2.2.2.1 h1
        · simp [abs2, h3] at h2
      · by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs1] at h1; rw [ite_eq_left h3, Finset.mem_filter] at h1; exact h1.2.2.2.2.1 h2
        · simp [abs1, h3] at h1
      · by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs1] at h1; rw [ite_eq_left h3, Finset.mem_filter] at h1; dsimp only [abs2] at h2; rw [ite_eq_left h3, Finset.mem_filter] at h2
          exact habs_disj (i := 0) (j := 1) h3.1 h3.2 x h1.2.1 h1.2.2.1 W.u₁ W.w₁ W.u₂ W.w₂
            ⟨(hB1_dist h3.1).1, (hB2_dist h3.2).1,
              fun h => Finset.disjoint_left.1 W.hB12 W.hu₁ (h ▸ W.hw₂),
              fun h => Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₂) W.hw₁⟩ h1.2.2.2.2.2.2 h2.2.2.2.2.2.2
        · simp [abs1, h3] at h1
    hK13 := Finset.disjoint_left.2 fun x hx1 hx3 => by
      rcases Finset.mem_union.1 hx1 with h1 | h1 <;> rcases Finset.mem_union.1 hx3 with h3' | h3'
      · exact Finset.disjoint_left.1 hdisj13 h1 h3'
      · by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs3] at h3'; rw [ite_eq_left h3, Finset.mem_filter] at h3'; exact h3'.2.2.2.1 h1
        · simp [abs3, h3] at h3'
      · by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs1] at h1; rw [ite_eq_left h3, Finset.mem_filter] at h1; exact h1.2.2.2.2.2.1 h3'
        · simp [abs1, h3] at h1
      · by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs1] at h1; rw [ite_eq_left h3, Finset.mem_filter] at h1; dsimp only [abs3] at h3'; rw [ite_eq_left h3, Finset.mem_filter] at h3'
          exact habs_disj (i := 0) (j := 2) h3.1 h3.2 x h1.2.1 h1.2.2.1 W.u₁ W.w₁ W.u₃ W.w₃
            ⟨(hB1_dist h3.1).2.1, (hB2_dist h3.2).2.1,
              fun h => Finset.disjoint_left.1 W.hB12 W.hu₁ (h ▸ W.hw₃),
              fun h => Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₃) W.hw₁⟩ h1.2.2.2.2.2.2 h3'.2.2.2.2.2.2
        · simp [abs1, h3] at h1
    hK23 := Finset.disjoint_left.2 fun x hx2 hx3 => by
      rcases Finset.mem_union.1 hx2 with h2' | h2' <;> rcases Finset.mem_union.1 hx3 with h3' | h3'
      · exact Finset.disjoint_left.1 hdisj23 h2' h3'
      · by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs3] at h3'; rw [ite_eq_left h3, Finset.mem_filter] at h3'; exact h3'.2.2.2.2.1 h2'
        · simp [abs3, h3] at h3'
      · by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs2] at h2'; rw [ite_eq_left h3, Finset.mem_filter] at h2'; exact h2'.2.2.2.2.2.1 h3'
        · simp [abs2, h3] at h2'
      · by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs2] at h2'; rw [ite_eq_left h3, Finset.mem_filter] at h2'; dsimp only [abs3] at h3'; rw [ite_eq_left h3, Finset.mem_filter] at h3'
          exact habs_disj (i := 1) (j := 2) h3.1 h3.2 x h2'.2.1 h2'.2.2.1 W.u₂ W.w₂ W.u₃ W.w₃
            ⟨(hB1_dist h3.1).2.2, (hB2_dist h3.2).2.2,
              fun h => Finset.disjoint_left.1 W.hB12 W.hu₂ (h ▸ W.hw₃),
              fun h => Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₃) W.hw₂⟩ h2'.2.2.2.2.2.2 h3'.2.2.2.2.2.2
        · simp [abs2, h3] at h2'
    hK₁B₁ := Finset.disjoint_left.2 fun x hx hB => (Finset.mem_union.1 hx).elim
      (fun h => (Finset.mem_filter.1 h).2.1 hB) (fun h => by
        by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs1] at h; rw [ite_eq_left h3, Finset.mem_filter] at h; exact h.2.1 hB
        · simp [abs1, h3] at h)
    hK₁B₂ := Finset.disjoint_left.2 fun x hx hB => (Finset.mem_union.1 hx).elim
      (fun h => (Finset.mem_filter.1 h).2.2.1 hB) (fun h => by
        by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs1] at h; rw [ite_eq_left h3, Finset.mem_filter] at h; exact h.2.2.1 hB
        · simp [abs1, h3] at h)
    hK₂B₁ := Finset.disjoint_left.2 fun x hx hB => (Finset.mem_union.1 hx).elim
      (fun h => (Finset.mem_filter.1 h).2.1 hB) (fun h => by
        by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs2] at h; rw [ite_eq_left h3, Finset.mem_filter] at h; exact h.2.1 hB
        · simp [abs2, h3] at h)
    hK₂B₂ := Finset.disjoint_left.2 fun x hx hB => (Finset.mem_union.1 hx).elim
      (fun h => (Finset.mem_filter.1 h).2.2.1 hB) (fun h => by
        by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs2] at h; rw [ite_eq_left h3, Finset.mem_filter] at h; exact h.2.2.1 hB
        · simp [abs2, h3] at h)
    hK₃B₁ := Finset.disjoint_left.2 fun x hx hB => (Finset.mem_union.1 hx).elim
      (fun h => (Finset.mem_filter.1 h).2.1 hB) (fun h => by
        by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs3] at h; rw [ite_eq_left h3, Finset.mem_filter] at h; exact h.2.1 hB
        · simp [abs3, h3] at h)
    hK₃B₂ := Finset.disjoint_left.2 fun x hx hB => (Finset.mem_union.1 hx).elim
      (fun h => (Finset.mem_filter.1 h).2.2.1 hB) (fun h => by
        by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs3] at h; rw [ite_eq_left h3, Finset.mem_filter] at h; exact h.2.2.1 hB
        · simp [abs3, h3] at h)
    hu₁ := W.hu₁, hu₂ := W.hu₂, hu₃ := W.hu₃, hw₁ := W.hw₁, hw₂ := W.hw₂, hw₃ := W.hw₃
    hB₁_shape := W.hB₁_shape, hB₂_shape := W.hB₂_shape
    hp₁_path := W.hp₁, hp₂_path := W.hp₂, hp₃_path := W.hp₃
    ha_p₁ := W.ha₁, hb_p₂ := W.ha₂, hc_p₃ := W.ha₃
    hp₁_in := fun x hx => by
      by_cases h1 : x ∈ W.B₁; · exact Or.inl (W.hp₁_B₁ x hx h1)
      by_cases h2' : x ∈ W.B₂; · exact Or.inr (Or.inl (W.hp₁_B₂ x hx h2'))
      exact Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨Finset.mem_univ x, h1, h2', x, hx, h1, h2', HasPathIn.refl (houtB.2 ⟨h1, h2'⟩)⟩)))
    hp₂_in := fun x hx => by
      by_cases h1 : x ∈ W.B₁; · exact Or.inl (W.hp₂_B₁ x hx h1)
      by_cases h2' : x ∈ W.B₂; · exact Or.inr (Or.inl (W.hp₂_B₂ x hx h2'))
      exact Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨Finset.mem_univ x, h1, h2', x, hx, h1, h2', HasPathIn.refl (houtB.2 ⟨h1, h2'⟩)⟩)))
    hp₃_in := fun x hx => by
      by_cases h1 : x ∈ W.B₁; · exact Or.inl (W.hp₃_B₁ x hx h1)
      by_cases h2' : x ∈ W.B₂; · exact Or.inr (Or.inl (W.hp₃_B₂ x hx h2'))
      exact Or.inr (Or.inr (Finset.mem_union_left _ (Finset.mem_filter.2
        ⟨Finset.mem_univ x, h1, h2', x, hx, h1, h2', HasPathIn.refl (houtB.2 ⟨h1, h2'⟩)⟩)))
    hbound₁ := fun x hx y hxy => (Finset.mem_union.1 hx).elim
      (fun h => (hbound0_1 x h y hxy).imp (Finset.mem_union_left _) id)
      (fun h => by
        by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs1] at h; rw [ite_eq_left h3, Finset.mem_filter] at h
          rcases habs_step x y h3 h.2 hxy with hy' | hy'
          · exact Or.inl (Finset.mem_union_right _ (by dsimp only [abs1]; rw [ite_eq_left h3, Finset.mem_filter]; exact ⟨Finset.mem_univ y, hy'⟩))
          · exact Or.inr hy'
        · simp [abs1, h3] at h)
    hbound₂ := fun x hx y hxy => (Finset.mem_union.1 hx).elim
      (fun h => (hbound0_2 x h y hxy).imp (Finset.mem_union_left _) id)
      (fun h => by
        by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs2] at h; rw [ite_eq_left h3, Finset.mem_filter] at h
          rcases habs_step x y h3 h.2 hxy with hy' | hy'
          · exact Or.inl (Finset.mem_union_right _ (by dsimp only [abs2]; rw [ite_eq_left h3, Finset.mem_filter]; exact ⟨Finset.mem_univ y, hy'⟩))
          · exact Or.inr hy'
        · simp [abs2, h3] at h)
    hbound₃ := fun x hx y hxy => (Finset.mem_union.1 hx).elim
      (fun h => (hbound0_3 x h y hxy).imp (Finset.mem_union_left _) id)
      (fun h => by
        by_cases h3 : 3 ≤ W.B₁.card ∧ 3 ≤ W.B₂.card
        · dsimp only [abs3] at h; rw [ite_eq_left h3, Finset.mem_filter] at h
          rcases habs_step x y h3 h.2 hxy with hy' | hy'
          · exact Or.inl (Finset.mem_union_right _ (by dsimp only [abs3]; rw [ite_eq_left h3, Finset.mem_filter]; exact ⟨Finset.mem_univ y, hy'⟩))
          · exact Or.inr hy'
        · simp [abs3, h3] at h)
    htype3_clean := fun h31 h32 => by
      refine ⟨?_, ?_⟩
      · ext x; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases hx1 : x ∈ W.B₁; · exact Or.inl (Or.inl (Or.inl (Or.inl hx1)))
        by_cases hx2 : x ∈ W.B₂; · exact Or.inl (Or.inl (Or.inl (Or.inr hx2)))
        by_cases hnk1 : x ∈ K₀₁; · exact Or.inl (Or.inl (Or.inr (Finset.mem_union_left _ hnk1)))
        by_cases hnk2 : x ∈ K₀₂; · exact Or.inl (Or.inr (Finset.mem_union_left _ hnk2))
        by_cases hnk3 : x ∈ K₀₃; · exact Or.inr (Finset.mem_union_left _ hnk3)
        rcases htype3_comp h31 h32 x hx1 hx2 hnk1 hnk2 hnk3 with ha1 | ha2 | ha3
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_union_right _ ha1)))
        · exact Or.inl (Or.inr (Finset.mem_union_right _ ha2))
        · exact Or.inr (Finset.mem_union_right _ ha3)
      · intro x hx y hy hxy
        by_contra hnot
        have hQ : (Walk.cons hxy Walk.nil).IsPath := by
          rw [Walk.isPath_def]; simp [G.ne_of_adj hxy]
        exact hno (wmCore_cycle_of_B1_B2_path W h31 h32 hx hy hnot (.cons hxy .nil) hQ
          (fun z hz _ => by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz; exact hz))
  }⟩

end Erdos916Proofs
