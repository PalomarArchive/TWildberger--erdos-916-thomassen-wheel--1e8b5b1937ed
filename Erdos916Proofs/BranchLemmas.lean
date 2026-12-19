/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos916Proofs.LiftLemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Branch Decomposition & Lifting Lemmas for Thomassen's Theorem

Provides:
* `IndHyp`: strong-induction hypothesis bundle in universe `Type`.
* `WMDecompG`: lifts `WatkinsMesnerDecomp (G.induce {z}ᶜ)` directly into `Finset V` inside `G`.
* `wm_decomp_of_not_good`: extracts `WMDecompG` from `IsThreeConnected G`, `G.neighborFinset z`,
  and `¬ IsGoodVertex G z`.
* `card_good_in_K_of_d0`: handles `H = addApex (G[K ∪ {u, w}]) u w a` with `e(K ∪ {u, w}) = 2|K| + 1`
  (`2 ≤ |K|`), returning either `4` good vertices in `K ∪ {u, w}`, or `2` in `K` (and `3` in
  `K ∪ {u, w}` when `u` and `w` also lift).
* `exists_good_in_K_of_d1_nonadj`: handles `F = G[K ∪ {u, w}]` with `e(F) = 2|K|` and
  `¬ G.Adj u w` (`2 ≤ |K|`), returning a good vertex in `K \ {a}`.
-/

@[expose] public section

open SimpleGraph

namespace Erdos916Proofs

/-- Strong-induction bundle on `Fintype.card W < n` in universe `Type`. -/
def IndHyp (n : ℕ) : Prop :=
  (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W < n → 4 ≤ Fintype.card W → 2 * Fintype.card W - 2 ≤ H.edgeFinset.card →
      4 ≤ (goodSet H).card) ∧
  (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W < n → IsThreeConnected H → 5 ≤ Fintype.card W →
    H.edgeFinset.card = 2 * Fintype.card W - 2 →
      5 ≤ (goodSet H).card ∨ ∀ x ∈ goodSet H, ∀ y ∈ goodSet H, ¬ H.Adj x y) ∧
  (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] (z : W),
    Fintype.card W < n → IsThreeConnected H → 5 ≤ Fintype.card W →
    H.edgeFinset.card = 2 * Fintype.card W - 2 → H.degree z = 3 →
      1 ≤ (goodSet H \ ({z} ∪ H.neighborFinset z)).card)

/-- `IsTwoConnectedSet` transfers from an induced subgraph to `G`. -/
lemma isTwoConnectedSet_of_induce_map {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Set V} {B : Finset S} (hB : IsTwoConnectedSet (G.induce S) B) :
    IsTwoConnectedSet G (B.image Subtype.val) := by
  refine ⟨by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hB.1, fun x hx => ?_⟩
  rcases Finset.mem_image.1 hx with ⟨⟨xv, hxv⟩, hxB, rfl⟩
  have hsub := hB.2 ⟨xv, hxv⟩ hxB
  refine ⟨?_, fun u hu w hw => ?_⟩
  · rcases hsub.1 with ⟨⟨yv, hyv⟩, hy⟩
    refine ⟨yv, ?_⟩
    have hy' := Finset.mem_erase.1 (Finset.mem_coe.1 hy)
    exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hy'.1 (Subtype.ext h),
      Finset.mem_image.2 ⟨⟨yv, hyv⟩, hy'.2, rfl⟩⟩)
  · have hu' := Finset.mem_erase.1 (Finset.mem_coe.1 hu)
    have hw' := Finset.mem_erase.1 (Finset.mem_coe.1 hw)
    obtain ⟨⟨uv, huv⟩, huB, rfl⟩ := Finset.mem_image.1 hu'.2
    obtain ⟨⟨wv, hwv⟩, hwB, rfl⟩ := Finset.mem_image.1 hw'.2
    have hu_in : (⟨uv, huv⟩ : S) ∈ ((B.erase ⟨xv, hxv⟩ : Finset S) : Set S) :=
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hu'.1 (congrArg Subtype.val h), huB⟩)
    have hw_in : (⟨wv, hwv⟩ : S) ∈ ((B.erase ⟨xv, hxv⟩ : Finset S) : Set S) :=
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hw'.1 (congrArg Subtype.val h), hwB⟩)
    obtain ⟨p, hp, hpS⟩ := hsub.2 ⟨uv, huv⟩ hu_in ⟨wv, hwv⟩ hw_in
    let hom : G.induce S →g G := ⟨Subtype.val, fun h => h⟩
    refine ⟨p.map hom, (Walk.isPath_map_iff_of_injective Subtype.val_injective).2 hp, fun y hy => ?_⟩
    have hy' : y ∈ p.support.map hom := by simpa [Walk.support_map] using hy
    rcases List.mem_map.1 hy' with ⟨⟨yv, hyv⟩, hy_p, rfl⟩
    have hym := Finset.mem_erase.1 (Finset.mem_coe.1 (hpS ⟨yv, hyv⟩ hy_p))
    exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨fun h => hym.1 (Subtype.ext h),
      Finset.mem_image.2 ⟨⟨yv, hyv⟩, hym.2, rfl⟩⟩)

/-- A Watkins–Mesner decomposition of `G - z` lifted directly to `Finset V` inside `G`. -/
structure WMDecompG {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (z a₁ a₂ a₃ : V) where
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
  hzB₁ : z ∉ B₁
  hzB₂ : z ∉ B₂
  hzK₁ : z ∉ K₁
  hzK₂ : z ∉ K₂
  hzK₃ : z ∉ K₃
  hB₁_ne : B₁.Nonempty
  hB₂_ne : B₂.Nonempty
  hB12 : Disjoint B₁ B₂
  hK₁_a : a₁ ∈ K₁
  hK₂_a : a₂ ∈ K₂
  hK₃_a : a₃ ∈ K₃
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
  ha₁_p₁ : a₁ ∈ p₁.support
  ha₂_p₂ : a₂ ∈ p₂.support
  ha₃_p₃ : a₃ ∈ p₃.support
  hp₁_in : ∀ x ∈ p₁.support, x = u₁ ∨ x = w₁ ∨ x ∈ K₁
  hp₂_in : ∀ x ∈ p₂.support, x = u₂ ∨ x = w₂ ∨ x ∈ K₂
  hp₃_in : ∀ x ∈ p₃.support, x = u₃ ∨ x = w₃ ∨ x ∈ K₃
  hbound₁ : ∀ x ∈ K₁, ∀ y, G.Adj x y → y ∈ K₁ ∨ y = u₁ ∨ y = w₁ ∨ (x = a₁ ∧ y = z)
  hbound₂ : ∀ x ∈ K₂, ∀ y, G.Adj x y → y ∈ K₂ ∨ y = u₂ ∨ y = w₂ ∨ (x = a₂ ∧ y = z)
  hbound₃ : ∀ x ∈ K₃, ∀ y, G.Adj x y → y ∈ K₃ ∨ y = u₃ ∨ y = w₃ ∨ (x = a₃ ∧ y = z)
  htype3_clean : 3 ≤ B₁.card → 3 ≤ B₂.card →
    B₁ ∪ B₂ ∪ K₁ ∪ K₂ ∪ K₃ = Finset.univ.erase z ∧
    (∀ x ∈ B₁, ∀ y ∈ B₂, G.Adj x y →
      (x = u₁ ∧ y = w₁) ∨ (x = u₂ ∧ y = w₂) ∨ (x = u₃ ∧ y = w₃))

/-- Swap `B₁` and `B₂` in `WMDecompG` (for WLOG `B₂.card ≤ B₁.card`). -/
def WMDecompG.swap {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {z a₁ a₂ a₃ : V} (W : WMDecompG G z a₁ a₂ a₃) : WMDecompG G z a₁ a₂ a₃ where
  B₁ := W.B₂; B₂ := W.B₁
  K₁ := W.K₁; K₂ := W.K₂; K₃ := W.K₃
  u₁ := W.w₁; u₂ := W.w₂; u₃ := W.w₃
  w₁ := W.u₁; w₂ := W.u₂; w₃ := W.u₃
  p₁ := W.p₁.reverse; p₂ := W.p₂.reverse; p₃ := W.p₃.reverse
  hzB₁ := W.hzB₂; hzB₂ := W.hzB₁
  hzK₁ := W.hzK₁; hzK₂ := W.hzK₂; hzK₃ := W.hzK₃
  hB₁_ne := W.hB₂_ne; hB₂_ne := W.hB₁_ne; hB12 := W.hB12.symm
  hK₁_a := W.hK₁_a; hK₂_a := W.hK₂_a; hK₃_a := W.hK₃_a
  hK12 := W.hK12; hK13 := W.hK13; hK23 := W.hK23
  hK₁B₁ := W.hK₁B₂; hK₁B₂ := W.hK₁B₁
  hK₂B₁ := W.hK₂B₂; hK₂B₂ := W.hK₂B₁
  hK₃B₁ := W.hK₃B₂; hK₃B₂ := W.hK₃B₁
  hu₁ := W.hw₁; hu₂ := W.hw₂; hu₃ := W.hw₃
  hw₁ := W.hu₁; hw₂ := W.hu₂; hw₃ := W.hu₃
  hB₁_shape := W.hB₂_shape; hB₂_shape := W.hB₁_shape
  hp₁_path := W.hp₁_path.reverse; hp₂_path := W.hp₂_path.reverse; hp₃_path := W.hp₃_path.reverse
  ha₁_p₁ := by simpa [Walk.support_reverse] using W.ha₁_p₁
  ha₂_p₂ := by simpa [Walk.support_reverse] using W.ha₂_p₂
  ha₃_p₃ := by simpa [Walk.support_reverse] using W.ha₃_p₃
  hp₁_in := fun x hx => by rcases W.hp₁_in x (by simpa [Walk.support_reverse] using hx) with h | h | h <;> tauto
  hp₂_in := fun x hx => by rcases W.hp₂_in x (by simpa [Walk.support_reverse] using hx) with h | h | h <;> tauto
  hp₃_in := fun x hx => by rcases W.hp₃_in x (by simpa [Walk.support_reverse] using hx) with h | h | h <;> tauto
  hbound₁ := fun x hx y hxy => by rcases W.hbound₁ x hx y hxy with h | h | h | h <;> tauto
  hbound₂ := fun x hx y hxy => by rcases W.hbound₂ x hx y hxy with h | h | h | h <;> tauto
  hbound₃ := fun x hx y hxy => by rcases W.hbound₃ x hx y hxy with h | h | h | h <;> tauto
  htype3_clean := fun h32 h31 => by
    obtain ⟨hun, hcr⟩ := W.htype3_clean h31 h32
    refine ⟨?_, fun x hx y hy hxy => ?_⟩
    · rw [← hun]; ext v; simp only [Finset.mem_union]; tauto
    · rcases hcr y hy x hx hxy.symm with h | h | h <;> tauto

/-- Extract a lifted `WMDecompG` from `¬ IsGoodVertex G z` in a 3-connected graph. -/
lemma wm_decomp_of_not_good {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : IsThreeConnected G) {z a₁ a₂ a₃ : V}
    (hz_n : G.neighborFinset z = {a₁, a₂, a₃})
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hz1 : z ≠ a₁) (hz2 : z ≠ a₂) (hz3 : z ≠ a₃)
    (hnot : ¬ IsGoodVertex G z) :
    Nonempty (WMDecompG G z a₁ a₂ a₃) := by
  let S : Set V := {z}ᶜ
  let Gz : SimpleGraph S := G.induce S
  have ha₁S : a₁ ∈ S := hz1.symm
  have ha₂S : a₂ ∈ S := hz2.symm
  have ha₃S : a₃ ∈ S := hz3.symm
  have h2conn : IsTwoConnected Gz := by
    have hc : Fintype.card S = Fintype.card V - 1 := by
      let e : S ≃ (Finset.univ.erase z : Finset V) :=
        ⟨fun x => ⟨x.val, Finset.mem_erase.2 ⟨Set.mem_compl_singleton_iff.1 x.property, Finset.mem_univ _⟩⟩,
         fun x => ⟨x.val, Set.mem_compl_singleton_iff.2 (Finset.mem_erase.1 x.property).1⟩,
         fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
    refine ⟨by have := h3.1; omega, fun x => ⟨?_, fun u hu w hw => ?_⟩⟩
    · have hne : (({x}ᶜ : Set S)).Nonempty := by
        have hlt : 1 < Fintype.card S := by have := h3.1; omega
        obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card hlt x
        exact ⟨y, Set.mem_compl_singleton_iff.2 hy⟩
      exact hne
    · have hxu : u.val ≠ x.val := fun h => (Set.mem_compl_singleton_iff.1 hu) (Subtype.ext h)
      have hxw : w.val ≠ x.val := fun h => (Set.mem_compl_singleton_iff.1 hw) (Subtype.ext h)
      obtain ⟨p, hp, hpS⟩ := (h3.2 z x.val).2 u.val (by simp [show u.val ≠ z from u.property, hxu])
        w.val (by simp [show w.val ≠ z from w.property, hxw])
      have hp_in_S : ∀ y ∈ p.support, y ∈ S := fun y hy =>
        Set.mem_compl_singleton_iff.2 fun h => hpS y hy (by simp [h])
      let q : Gz.Walk u w := p.induce S hp_in_S
      have hval : ∀ {a b : V} (r : G.Walk a b) (hr : ∀ y ∈ r.support, y ∈ S),
          (r.induce S hr).support.map Subtype.val = r.support := by
        intro a b r hr; induction r with
        | nil => rfl
        | cons _ _ ih => simp only [Walk.induce_cons, Walk.support_cons, List.map_cons, ih]
      refine ⟨q, ?_, fun y hy => ?_⟩
      · rw [Walk.isPath_def]
        exact List.Nodup.of_map Subtype.val ((hval p hp_in_S).symm ▸ hp.support_nodup)
      · have hyv : y.val ∈ p.support := by
          rw [← hval p hp_in_S]; exact List.mem_map_of_mem hy
        exact Set.mem_compl_singleton_iff.2 fun h => hpS y.val hyv (by simp [congrArg Subtype.val h])
  have hno_cyc : ¬ HasCycleThree Gz ⟨a₁, ha₁S⟩ ⟨a₂, ha₂S⟩ ⟨a₃, ha₃S⟩ := by
    rintro ⟨u, cy, hcy, h1, h2, h3'⟩
    let hom : Gz →g G := ⟨Subtype.val, fun h => h⟩
    let cG : G.Walk u.val u.val := cy.map hom
    have hcG : cG.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · rw [show cG.edges = cy.edges.map (Sym2.map hom) from Walk.edges_map hom cy]
        exact hcy.isTrail.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
      · intro hnil
        have : cG.length = 0 := by simp [hnil]
        rw [show cG.length = cy.length from Walk.length_map hom cy] at this
        exact hcy.ne_nil (by cases cy with | nil => rfl | cons _ _ => simp at this)
      · rw [show cG.support.tail = cy.support.tail.map hom by
          rw [show cG.support = cy.support.map hom from Walk.support_map hom cy, List.map_tail]]
        exact hcy.support_nodup.map Subtype.val_injective
    apply hnot
    refine ⟨u.val, cG, hcG, ?_, {a₁, a₂, a₃}, by simp [h12, h13, h23], fun w hw => ?_⟩
    · intro hmz
      have hmz' : z ∈ cy.support.map hom := by simpa [cG, Walk.support_map] using hmz
      rcases List.mem_map.1 hmz' with ⟨y, _, hyz⟩
      exact y.property hyz
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      have h_adj : G.Adj z w := (SimpleGraph.mem_neighborFinset G z w).1 (hz_n.symm ▸ by simp [hw])
      refine ⟨?_, h_adj⟩
      change w ∈ (cy.map hom).support
      rw [Walk.support_map, List.mem_map]
      rcases hw with rfl | rfl | rfl
      · exact ⟨⟨_, ha₁S⟩, h1, rfl⟩
      · exact ⟨⟨_, ha₂S⟩, h2, rfl⟩
      · exact ⟨⟨_, ha₃S⟩, h3', rfl⟩
  have ⟨W⟩ := watkins_mesner h2conn
    (show (⟨a₁, ha₁S⟩ : S) ≠ ⟨a₂, ha₂S⟩ from fun h => h12 (congrArg Subtype.val h))
    (show (⟨a₁, ha₁S⟩ : S) ≠ ⟨a₃, ha₃S⟩ from fun h => h13 (congrArg Subtype.val h))
    (show (⟨a₂, ha₂S⟩ : S) ≠ ⟨a₃, ha₃S⟩ from fun h => h23 (congrArg Subtype.val h))
    hno_cyc
  let hom : Gz →g G := ⟨Subtype.val, fun h => h⟩
  have hnotz : ∀ (B : Finset S), z ∉ B.image Subtype.val := fun B hm => by
    rcases Finset.mem_image.1 hm with ⟨y, _, hy⟩; exact y.property hy
  have hdisj : ∀ {A B : Finset S}, Disjoint A B → Disjoint (A.image Subtype.val) (B.image Subtype.val) :=
    fun h => Finset.disjoint_left.2 fun x hx1 hx2 => by
      rcases Finset.mem_image.1 hx1 with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.1 hx2 with ⟨y₂, hy₂, hEq⟩
      exact Finset.disjoint_left.1 h hy₁ (Subtype.ext hEq ▸ hy₂)
  have hmem_im : ∀ {A : Finset S} {x : V}, x ∈ A.image Subtype.val →
      ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ A := fun hx => by
    rcases Finset.mem_image.1 hx with ⟨⟨y, hy⟩, hyA, rfl⟩; exact ⟨hy, hyA⟩
  have hbound_tr : ∀ {K K' K'' : Finset S} {u w : S} {a : V} {haS : a ∈ S}
      (_haK : (⟨a, haS⟩ : S) ∈ K),
      Disjoint K K' → Disjoint K K'' →
      (∀ (x : S), x ∈ K → ∀ (y : S), Gz.Adj x y → y ∈ K ∨ y = u ∨ y = w) →
      (∀ (x : V), x ∈ ({a₁, a₂, a₃} : Finset V) → x = a ∨ x ∈ K'.image Subtype.val ∨ x ∈ K''.image Subtype.val) →
      ∀ x ∈ K.image Subtype.val, ∀ y : V, G.Adj x y →
        y ∈ K.image Subtype.val ∨ y = u.val ∨ y = w.val ∨ (x = a ∧ y = z) :=
    fun _ hd1 hd2 hb hpart x hx y hxy => by
      obtain ⟨hxS, hxK⟩ := hmem_im hx
      by_cases hyz : y = z
      · have hxn : x ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z x).2 (hyz ▸ hxy.symm)
        rw [hz_n] at hxn
        rcases hpart x hxn with rfl | h1 | h2
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, hyz⟩))
        · exact (Finset.disjoint_left.1 (hdisj hd1) hx h1).elim
        · exact (Finset.disjoint_left.1 (hdisj hd2) hx h2).elim
      · rcases hb ⟨x, hxS⟩ hxK ⟨y, hyz⟩ hxy with h | h | h
        · exact Or.inl (Finset.mem_image.2 ⟨⟨y, hyz⟩, h, rfl⟩)
        · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · exact Or.inr (Or.inr (Or.inl (congrArg Subtype.val h)))
  refine ⟨{
    B₁ := W.B₁.image Subtype.val, B₂ := W.B₂.image Subtype.val,
    K₁ := W.K₁.image Subtype.val, K₂ := W.K₂.image Subtype.val, K₃ := W.K₃.image Subtype.val,
    u₁ := W.u₁.val, u₂ := W.u₂.val, u₃ := W.u₃.val,
    w₁ := W.w₁.val, w₂ := W.w₂.val, w₃ := W.w₃.val,
    p₁ := W.p₁.map hom, p₂ := W.p₂.map hom, p₃ := W.p₃.map hom,
    hzB₁ := hnotz W.B₁, hzB₂ := hnotz W.B₂,
    hzK₁ := hnotz W.K₁, hzK₂ := hnotz W.K₂, hzK₃ := hnotz W.K₃,
    hB₁_ne := W.hB₁_ne.image _, hB₂_ne := W.hB₂_ne.image _,
    hB12 := hdisj W.hB12,
    hK₁_a := Finset.mem_image.2 ⟨⟨a₁, ha₁S⟩, W.hK₁_a, rfl⟩,
    hK₂_a := Finset.mem_image.2 ⟨⟨a₂, ha₂S⟩, W.hK₂_b, rfl⟩,
    hK₃_a := Finset.mem_image.2 ⟨⟨a₃, ha₃S⟩, W.hK₃_c, rfl⟩,
    hK12 := hdisj W.hK12, hK13 := hdisj W.hK13, hK23 := hdisj W.hK23,
    hK₁B₁ := hdisj W.hK₁B₁, hK₁B₂ := hdisj W.hK₁B₂,
    hK₂B₁ := hdisj W.hK₂B₁, hK₂B₂ := hdisj W.hK₂B₂,
    hK₃B₁ := hdisj W.hK₃B₁, hK₃B₂ := hdisj W.hK₃B₂,
    hu₁ := Finset.mem_image_of_mem _ W.hu₁,
    hu₂ := Finset.mem_image_of_mem _ W.hu₂,
    hu₃ := Finset.mem_image_of_mem _ W.hu₃,
    hw₁ := Finset.mem_image_of_mem _ W.hw₁,
    hw₂ := Finset.mem_image_of_mem _ W.hw₂,
    hw₃ := Finset.mem_image_of_mem _ W.hw₃,
    hB₁_shape := W.hB₁_shape.imp
      (fun ⟨hc, h1, h2⟩ => ⟨by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hc,
        congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
      (fun ⟨h2c, h1, h2, h3'⟩ => ⟨isTwoConnectedSet_of_induce_map h2c,
        fun h => h1 (Subtype.ext h), fun h => h2 (Subtype.ext h), fun h => h3' (Subtype.ext h)⟩),
    hB₂_shape := W.hB₂_shape.imp
      (fun ⟨hc, h1, h2⟩ => ⟨by rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hc,
        congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
      (fun ⟨h2c, h1, h2, h3'⟩ => ⟨isTwoConnectedSet_of_induce_map h2c,
        fun h => h1 (Subtype.ext h), fun h => h2 (Subtype.ext h), fun h => h3' (Subtype.ext h)⟩),
    hp₁_path := (Walk.isPath_map_iff_of_injective Subtype.val_injective).2 W.hp₁_path,
    hp₂_path := (Walk.isPath_map_iff_of_injective Subtype.val_injective).2 W.hp₂_path,
    hp₃_path := (Walk.isPath_map_iff_of_injective Subtype.val_injective).2 W.hp₃_path,
    ha₁_p₁ := by change a₁ ∈ (W.p₁.map hom).support; rw [Walk.support_map]; exact List.mem_map.2 ⟨⟨a₁, ha₁S⟩, W.ha_p₁, rfl⟩,
    ha₂_p₂ := by change a₂ ∈ (W.p₂.map hom).support; rw [Walk.support_map]; exact List.mem_map.2 ⟨⟨a₂, ha₂S⟩, W.hb_p₂, rfl⟩,
    ha₃_p₃ := by change a₃ ∈ (W.p₃.map hom).support; rw [Walk.support_map]; exact List.mem_map.2 ⟨⟨a₃, ha₃S⟩, W.hc_p₃, rfl⟩,
    hp₁_in := fun x hx => by
      have hx' : x ∈ W.p₁.support.map hom := by simpa [Walk.support_map] using hx
      rcases List.mem_map.1 hx' with ⟨y, hy, rfl⟩
      rcases W.hp₁_in y hy with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ h)),
    hp₂_in := fun x hx => by
      have hx' : x ∈ W.p₂.support.map hom := by simpa [Walk.support_map] using hx
      rcases List.mem_map.1 hx' with ⟨y, hy, rfl⟩
      rcases W.hp₂_in y hy with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ h)),
    hp₃_in := fun x hx => by
      have hx' : x ∈ W.p₃.support.map hom := by simpa [Walk.support_map] using hx
      rcases List.mem_map.1 hx' with ⟨y, hy, rfl⟩
      rcases W.hp₃_in y hy with h | h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ h)),
    hbound₁ := hbound_tr W.hK₁_a W.hK12 W.hK13 W.hbound₁ (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx1 | hx2 | hx3
      · exact Or.inl hx1
      · exact Or.inr (Or.inl (Finset.mem_image.2 ⟨⟨a₂, ha₂S⟩, W.hK₂_b, hx2.symm⟩))
      · exact Or.inr (Or.inr (Finset.mem_image.2 ⟨⟨a₃, ha₃S⟩, W.hK₃_c, hx3.symm⟩))),
    hbound₂ := hbound_tr W.hK₂_b W.hK12.symm W.hK23 W.hbound₂ (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx1 | hx2 | hx3
      · exact Or.inr (Or.inl (Finset.mem_image.2 ⟨⟨a₁, ha₁S⟩, W.hK₁_a, hx1.symm⟩))
      · exact Or.inl hx2
      · exact Or.inr (Or.inr (Finset.mem_image.2 ⟨⟨a₃, ha₃S⟩, W.hK₃_c, hx3.symm⟩))),
    hbound₃ := hbound_tr W.hK₃_c W.hK13.symm W.hK23.symm W.hbound₃ (fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx1 | hx2 | hx3
      · exact Or.inr (Or.inl (Finset.mem_image.2 ⟨⟨a₁, ha₁S⟩, W.hK₁_a, hx1.symm⟩))
      · exact Or.inr (Or.inr (Finset.mem_image.2 ⟨⟨a₂, ha₂S⟩, W.hK₂_b, hx2.symm⟩))
      · exact Or.inl hx3),
    htype3_clean := fun h31 h32 => by
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at h31 h32
      obtain ⟨hun, hcr⟩ := W.htype3_clean h31 h32
      refine ⟨?_, fun x hx y hy hxy => ?_⟩
      · ext v; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · intro hv; rcases hv with (((h | h) | h) | h) | h
          · exact fun heq => hnotz W.B₁ (heq ▸ h)
          · exact fun heq => hnotz W.B₂ (heq ▸ h)
          · exact fun heq => hnotz W.K₁ (heq ▸ h)
          · exact fun heq => hnotz W.K₂ (heq ▸ h)
          · exact fun heq => hnotz W.K₃ (heq ▸ h)
        · intro hvz
          have hm : (⟨v, hvz⟩ : S) ∈ W.B₁ ∪ W.B₂ ∪ W.K₁ ∪ W.K₂ ∪ W.K₃ := hun ▸ Finset.mem_univ _
          simp only [Finset.mem_union] at hm
          rcases hm with (((h | h) | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image.2 ⟨⟨v, hvz⟩, h, rfl⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨⟨v, hvz⟩, h, rfl⟩))))
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.2 ⟨⟨v, hvz⟩, h, rfl⟩)))
          · exact Or.inl (Or.inr (Finset.mem_image.2 ⟨⟨v, hvz⟩, h, rfl⟩))
          · exact Or.inr (Finset.mem_image.2 ⟨⟨v, hvz⟩, h, rfl⟩)
      · obtain ⟨hxS, hxB⟩ := hmem_im hx
        obtain ⟨hyS, hyB⟩ := hmem_im hy
        rcases hcr ⟨x, hxS⟩ hxB ⟨y, hyS⟩ hyB hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
        · exact Or.inr (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
        · exact Or.inr (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩)
  }⟩

/-! ### Branch Edge-Count & Lifting Lemmas -/

/-- If `K ∪ {u, w}` has `≥ 2|K| + 2` edges, IH gives `≥ 4` good vertices in `K ∪ {u, w}`. -/
lemma four_good_of_dense_branch {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHyp n)
    {K : Finset V} {u w : V} (huw : u ≠ w) (huK : u ∉ K) (hwK : w ∉ K)
    (hlt : K.card + 2 < n)
    (hdense : 2 * K.card + 2 ≤ (edgesIn G (K ∪ {u, w})).card) :
    4 ≤ (goodSet G ∩ (K ∪ {u, w})).card := by
  let S : Finset V := K ∪ {u, w}
  have hSc : S.card = K.card + 2 := by
    rw [Finset.card_union_of_disjoint (by simp [huK, hwK]), Finset.card_pair huw]
  have hSc_ft : Fintype.card (S : Set V) = K.card + 2 := by
    change Fintype.card ↥S = K.card + 2
    rw [Fintype.card_coe, hSc]
  have hF_edges : (G.induce (S : Set V)).edgeFinset.card = (edgesIn G S).card :=
    card_edgeFinset_induce_eq_card_edgesIn G S
  have hK2 : 2 ≤ K.card := by
    by_contra hlt2
    have hhi := twice_card_edgeFinset_le (G.induce (S : Set V))
    rw [hF_edges, hSc_ft] at hhi
    dsimp only [S] at hhi
    have hKc : K.card = 0 ∨ K.card = 1 := by omega
    rcases hKc with hc | hc <;> rw [hc] at hhi hdense <;> omega
  have h4 := ih.1 (S : Set V) (G.induce (S : Set V)) (by rw [hSc_ft]; exact hlt)
    (by rw [hSc_ft]; omega)
    (by rw [hF_edges, hSc_ft]; dsimp only [S]; omega)
  exact h4.trans card_goodSet_induce_le_inter

set_option maxHeartbeats 800000 in
/-- Core `dᵢ = 0, mᵢ ≥ 2` lemma: for `F = G[K ∪ {u, w}]` with `e(F) = 2|K| + 1` and
external paths between every pair of `{u, w, a}` avoiding `K \ {a}` internally (with `r_uw`
hitting a neighbor `t_a ∉ K ∪ {u, w}` of `a`), either:
* `4 ≤ (goodSet G ∩ (K ∪ {u, w})).card`, or
* `1 ≤ (goodSet G ∩ K).card`, AND if `u` and `w` also lift (via `t_u ∈ r_wa` adj to `u` and
  `t_w ∈ r_ua` adj to `w`), then `3 ≤ (goodSet G ∩ (K ∪ {u, w})).card`. -/
lemma good_of_addApex_d0 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHyp n)
    {K : Finset V} {u w a : V} (huw : u ≠ w) (huK : u ∉ K) (hwK : w ∉ K) (haK : a ∈ K)
    (hm2 : 2 ≤ K.card) (hlt : K.card + 3 < n)
    (heF : (edgesIn G (K ∪ {u, w})).card = 2 * K.card + 1)
    (hdegK : ∀ y ∈ K.erase a, 3 ≤ (G.neighborFinset y ∩ (K ∪ {u, w})).card)
    (r_uw : G.Walk u w) (hruw : r_uw.IsPath)
    (hruw_int : ∀ x ∈ r_uw.support, x ∈ K ∪ {u, w} → x = u ∨ x = w)
    {t_a : V} (hta_r : t_a ∈ r_uw.support) (hta_out : t_a ∉ K ∪ {u, w}) (hta_adj : G.Adj a t_a)
    (r_ua : G.Walk u a) (hrua : r_ua.IsPath)
    (hrua_int : ∀ x ∈ r_ua.support, x ∈ K ∪ {u, w} → x = u ∨ x = a)
    (hrua_len : 2 ≤ r_ua.length)
    (r_wa : G.Walk w a) (hrwa : r_wa.IsPath)
    (hrwa_int : ∀ x ∈ r_wa.support, x ∈ K ∪ {u, w} → x = w ∨ x = a)
    (hrwa_len : 2 ≤ r_wa.length)
    (hopt_uw : Option ({t_u : V // t_u ∈ r_wa.support ∧ t_u ∉ K ∪ {u, w} ∧ G.Adj u t_u} ×
                       {t_w : V // t_w ∈ r_ua.support ∧ t_w ∉ K ∪ {u, w} ∧ G.Adj w t_w})) :
    4 ≤ (goodSet G ∩ (K ∪ {u, w})).card ∨
    (1 ≤ (goodSet G ∩ K).card ∧
      (hopt_uw.isSome → 3 ≤ (goodSet G ∩ (K ∪ {u, w})).card)) := by
  classical
  let S : Finset V := K ∪ {u, w}
  have hSc : S.card = K.card + 2 := by
    rw [Finset.card_union_of_disjoint (by simp [huK, hwK]), Finset.card_pair huw]
  let F : SimpleGraph (S : Set V) := G.induce (S : Set V)
  have huS : u ∈ S := Finset.mem_union_right K (by simp)
  have hwS : w ∈ S := Finset.mem_union_right K (by simp)
  have haS : a ∈ S := Finset.mem_union_left {u, w} haK
  let u' : S := ⟨u, huS⟩
  let w' : S := ⟨w, hwS⟩
  let a' : S := ⟨a, haS⟩
  have huw' : u' ≠ w' := fun h => huw (congrArg Subtype.val h)
  have hua' : u' ≠ a' := fun h => by
    have heq : u = a := congrArg Subtype.val h
    exact huK (heq.symm ▸ haK)
  have hwa' : w' ≠ a' := fun h => by
    have heq : w = a := congrArg Subtype.val h
    exact hwK (heq.symm ▸ haK)
  have heF' : F.edgeFinset.card = 2 * K.card + 1 := by
    rw [card_edgeFinset_induce_eq_card_edgesIn, heF]
  -- If `F` is not 2-connected, `dense_piece_of_not_isTwoConnected` gives 4 good vertices in `S`!
  by_cases hF2 : IsTwoConnected F
  · let H : SimpleGraph (Option S) := addApex F u' w' a'
    have hS_ft : Fintype.card (S : Set V) = K.card + 2 := by
      change Fintype.card ↥S = K.card + 2
      rw [Fintype.card_coe, hSc]
    have hH_card : Fintype.card (Option S) = K.card + 3 := by
      rw [Fintype.card_option, Fintype.card_coe, hSc]
    have hH_edges : H.edgeFinset.card = 2 * (K.card + 3) - 2 := by
      have h1 := card_edgeSet_ncard_addApex F huw' hua' hwa'
      rw [ncard_edgeSet_eq_card_edgeFinset] at h1
      rw [ncard_edgeSet_eq_card_edgeFinset] at h1
      change (addApex F u' w' a').edgeFinset.card = 2 * (K.card + 3) - 2
      rw [h1, heF']
      omega
    have hpaths : ∀ x y : S, x ≠ y → (x = u' ∨ x = w' ∨ x = a') → (y = u' ∨ y = w' ∨ y = a') →
        ∃ r : G.Walk x.val y.val, r.IsPath ∧ 2 ≤ r.length ∧
          ∀ q ∈ r.support, ∀ v : S, q = v.val → v = x ∨ v = y := by
      intro x y hxy hx hy
      have hruw_len : 2 ≤ r_uw.length := by
        have haux : ∀ {x0 y0 : V} (r : G.Walk x0 y0), t_a ∈ r.support → t_a ≠ x0 → t_a ≠ y0 → 2 ≤ r.length := by
          intro x0 y0 r hm h1 h2; cases r with
          | nil => simp at hm; exact (h1 hm).elim
          | cons _ rest => cases rest with
            | nil => simp at hm; exact (hm.elim h1 h2).elim
            | cons _ _ => simp
        exact haux r_uw hta_r (fun h => hta_out (by rw [h]; exact huS)) (fun h => hta_out (by rw [h]; exact hwS))
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact ⟨r_uw, hruw, hruw_len, fun q hq v hv => by
          rcases hruw_int q hq (hv ▸ v.property) with h | h <;> [exact Or.inl (Subtype.ext (hv.symm.trans h)); exact Or.inr (Subtype.ext (hv.symm.trans h))]⟩
      · exact ⟨r_ua, hrua, hrua_len, fun q hq v hv => by
          rcases hrua_int q hq (hv ▸ v.property) with h | h <;> [exact Or.inl (Subtype.ext (hv.symm.trans h)); exact Or.inr (Subtype.ext (hv.symm.trans h))]⟩
      · exact ⟨r_uw.reverse, hruw.reverse, by simpa using hruw_len, fun q hq v hv => by
          rcases hruw_int q (by simpa [Walk.support_reverse] using hq) (hv ▸ v.property) with h | h <;> [exact Or.inr (Subtype.ext (hv.symm.trans h)); exact Or.inl (Subtype.ext (hv.symm.trans h))]⟩
      · exact (hxy rfl).elim
      · exact ⟨r_wa, hrwa, hrwa_len, fun q hq v hv => by
          rcases hrwa_int q hq (hv ▸ v.property) with h | h <;> [exact Or.inl (Subtype.ext (hv.symm.trans h)); exact Or.inr (Subtype.ext (hv.symm.trans h))]⟩
      · exact ⟨r_ua.reverse, hrua.reverse, by simpa using hrua_len, fun q hq v hv => by
          rcases hrua_int q (by simpa [Walk.support_reverse] using hq) (hv ▸ v.property) with h | h <;> [exact Or.inr (Subtype.ext (hv.symm.trans h)); exact Or.inl (Subtype.ext (hv.symm.trans h))]⟩
      · exact ⟨r_wa.reverse, hrwa.reverse, by simpa using hrwa_len, fun q hq v hv => by
          rcases hrwa_int q (by simpa [Walk.support_reverse] using hq) (hv ▸ v.property) with h | h <;> [exact Or.inr (Subtype.ext (hv.symm.trans h)); exact Or.inl (Subtype.ext (hv.symm.trans h))]⟩
      · exact (hxy rfl).elim
    let embS : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hlift_K : ∀ v : S, v.val ∈ K → IsGoodVertex H (some v) → IsGoodVertex G v.val :=
      fun v hvK hgv => by
        by_cases hva : v = a'
        · subst hva
          have hgv' : IsGoodVertex (addApex F a' u' w') (some a') :=
            isGoodVertex_of_embedding
              (⟨id, fun {x y} h => by
                cases x <;> cases y <;> dsimp only [id, addApex] at h ⊢ <;> tauto⟩ :
                addApex F u' w' a' →g addApex F a' u' w')
              Function.injective_id hgv
          exact isGoodVertex_of_add_apex_hit (a := a') (b := u') (c := w') embS
            (fun _ _ h => h) hgv' r_uw hruw
            (fun x hx y hy => by
              rcases hruw_int x hx (hy ▸ y.property) with h | h
              · exact Or.inl (Subtype.ext (hy.symm.trans h))
              · exact Or.inr (Subtype.ext (hy.symm.trans h)))
            hta_r (fun y heq => hta_out (heq ▸ y.property)) hta_adj
        · exact isGoodVertex_of_add_apex embS (fun _ _ h => h) hgv
            (fun h => by have heq : v.val = u := congrArg Subtype.val h; exact huK (heq ▸ hvK))
            (fun h => by have heq : v.val = w := congrArg Subtype.val h; exact hwK (heq ▸ hvK))
            hva hpaths
    have hlift_uw : hopt_uw.isSome → ∀ v : S, (v = u' ∨ v = w') →
        IsGoodVertex H (some v) → IsGoodVertex G v.val := fun hsome v hvuw hgv => by
      cases hopt_uw with
      | none => simp at hsome
      | some pair =>
        rcases pair with ⟨⟨tu, htu_r, htu_out, htu_adj⟩, ⟨tw, htw_r, htw_out, htw_adj⟩⟩
        rcases hvuw with rfl | rfl
        · exact isGoodVertex_of_add_apex_hit (a := u') (b := w') (c := a')
            embS (fun _ _ h => h) hgv
            r_wa hrwa
            (fun x hx y hy => by
              rcases hrwa_int x hx (hy ▸ y.property) with h | h
              · exact Or.inl (Subtype.ext (hy.symm.trans h))
              · exact Or.inr (Subtype.ext (hy.symm.trans h)))
            htu_r (fun y heq => htu_out (heq ▸ y.property)) htu_adj
        · have hgv' : IsGoodVertex (addApex F w' u' a') (some w') :=
            isGoodVertex_of_embedding
              (⟨id, fun {x y} h => by
                cases x <;> cases y <;> dsimp only [id, addApex] at h ⊢ <;> tauto⟩ :
                addApex F u' w' a' →g addApex F w' u' a')
              Function.injective_id hgv
          exact isGoodVertex_of_add_apex_hit (a := w') (b := u') (c := a')
            embS (fun _ _ h => h) hgv'
            r_ua hrua
            (fun x hx y hy => by
              rcases hrua_int x hx (hy ▸ y.property) with h | h
              · exact Or.inl (Subtype.ext (hy.symm.trans h))
              · exact Or.inr (Subtype.ext (hy.symm.trans h)))
            htw_r (fun y heq => htw_out (heq ▸ y.property)) htw_adj
    -- Now case-split on whether `H` is 3-connected!
    by_cases hH3 : IsThreeConnected H
    · right
      have hgoodH := ih.2.1 (Option S) H (by rw [hH_card]; exact hlt) hH3 (by rw [hH_card]; omega)
        (by rw [hH_card]; exact hH_edges)
      have hsub_K : ∀ A : Finset (Option S), A ⊆ goodSet H \ {none, some u', some w'} →
          A.card ≤ (goodSet G ∩ K).card := fun A hA => by
        let gval : Option S → V := fun o => o.elim a Subtype.val
        have hinj : Set.InjOn gval A := by
          intro o₁ h₁ o₂ h₂ heq
          have hn1 : o₁ ≠ none := fun h => by
            have hnot := (Finset.mem_sdiff.1 (hA h₁)).2
            exact hnot (by simp [h])
          have hn2 : o₂ ≠ none := fun h => by
            have hnot := (Finset.mem_sdiff.1 (hA h₂)).2
            exact hnot (by simp [h])
          cases o₁ with | none => exact (hn1 rfl).elim | some v₁ =>
          cases o₂ with | none => exact (hn2 rfl).elim | some v₂ =>
          exact congrArg some (Subtype.ext heq)
        have hsub : A.image gval ⊆ goodSet G ∩ K := by
          intro x hx; rcases Finset.mem_image.1 hx with ⟨o, ho, rfl⟩
          have hm := Finset.mem_sdiff.1 (hA ho)
          cases o with
          | none => simp at hm
          | some v =>
            have hv_ne_u : v ≠ u' := fun h => by simp [h] at hm
            have hv_ne_w : v ≠ w' := fun h => by simp [h] at hm
            have hvK : v.val ∈ K := by
              have hvS := v.property
              simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvS
              rcases hvS with h | h | h
              · exact h
              · exact (hv_ne_u (Subtype.ext h)).elim
              · exact (hv_ne_w (Subtype.ext h)).elim
            exact Finset.mem_inter.2 ⟨(mem_goodSet G v.val).2 (hlift_K v hvK ((mem_goodSet H _).1 hm.1)), hvK⟩
        calc A.card = (A.image gval).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (goodSet G ∩ K).card := Finset.card_le_card hsub
      have hcard_K : 2 ≤ (goodSet G ∩ K).card := by
        have h2 : 2 ≤ (goodSet H \ {none, some u', some w'}).card := by
          have hsd := Finset.card_sdiff_add_card_inter (goodSet H) ({none, some u', some w'} : Finset (Option S))
          have h3c : ({none, some u', some w'} : Finset (Option S)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (fun h => huw' (Option.some.inj h))]
          rcases hgoodH with h5 | hind
          · have hle : (goodSet H ∩ {none, some u', some w'}).card ≤ 3 :=
              (Finset.card_le_card Finset.inter_subset_right).trans h3c.le
            omega
          · have h4 := ih.1 (Option S) H (by rw [hH_card]; exact hlt) (by rw [hH_card]; omega)
              (by rw [hH_card]; exact hH_edges.ge)
            have hle2 : (goodSet H ∩ {none, some u', some w'}).card ≤ 2 := by
              by_contra hgt; push Not at hgt
              have heq3 : goodSet H ∩ {none, some u', some w'} = {none, some u', some w'} :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
              have hn_g : none ∈ goodSet H := (Finset.mem_inter.1 (by rw [heq3]; simp)).1
              have hu_g : some u' ∈ goodSet H := (Finset.mem_inter.1 (by rw [heq3]; simp)).1
              exact hind none hn_g (some u') hu_g (by simp [H, addApex])
            omega
        exact h2.trans (hsub_K _ Finset.Subset.rfl)
      refine ⟨Nat.le_trans (by decide) hcard_K, fun hsome => ?_⟩
      have h4 := ih.1 (Option S) H (by rw [hH_card]; exact hlt) (by rw [hH_card]; omega)
        (by rw [hH_card]; exact hH_edges.ge)
      have h3S : 3 ≤ (goodSet H \ {none}).card := by
        have hsd := Finset.card_sdiff_add_card_inter (goodSet H) ({none} : Finset (Option S))
        have hle : (goodSet H ∩ {none}).card ≤ 1 := by
          calc _ ≤ ({none} : Finset (Option S)).card := Finset.card_le_card Finset.inter_subset_right
            _ = 1 := by simp
        omega
      let gval : Option S → V := fun o => o.elim a Subtype.val
      have hinj : Set.InjOn gval (↑(goodSet H \ {none}) : Set (Option S)) := by
        intro o₁ h₁ o₂ h₂ heq
        have hn1 : o₁ ≠ none := by simpa using (Finset.mem_sdiff.1 (Finset.mem_coe.1 h₁)).2
        have hn2 : o₂ ≠ none := by simpa using (Finset.mem_sdiff.1 (Finset.mem_coe.1 h₂)).2
        cases o₁ with | none => exact (hn1 rfl).elim | some v₁ =>
        cases o₂ with | none => exact (hn2 rfl).elim | some v₂ =>
        exact congrArg some (Subtype.ext heq)
      have hsub : (goodSet H \ {none}).image gval ⊆ goodSet G ∩ S := by
        intro x hx; rcases Finset.mem_image.1 hx with ⟨o, ho, rfl⟩
        have hm := Finset.mem_sdiff.1 ho
        cases o with
        | none => simp at hm
        | some v =>
          refine Finset.mem_inter.2 ⟨(mem_goodSet G v.val).2 ?_, v.property⟩
          by_cases hvu : v = u'
          · exact hlift_uw hsome v (Or.inl hvu) ((mem_goodSet H _).1 hm.1)
          by_cases hvw : v = w'
          · exact hlift_uw hsome v (Or.inr hvw) ((mem_goodSet H _).1 hm.1)
          have hvK : v.val ∈ K := by
            have hvS := v.property
            simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvS
            rcases hvS with h | h | h
            · exact h
            · exact (hvu (Subtype.ext h)).elim
            · exact (hvw (Subtype.ext h)).elim
          exact hlift_K v hvK ((mem_goodSet H _).1 hm.1)
      calc 3 ≤ (goodSet H \ {none}).card := h3S
        _ = ((goodSet H \ {none}).image gval).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (goodSet G ∩ S).card := Finset.card_le_card hsub
    · -- `H` is NOT 3-connected, while `F` IS 2-connected!
      have hH2 : IsTwoConnected H := by
        refine ⟨by rw [hH_card]; omega, fun x => ?_⟩
        cases x with
        | none =>
          refine ⟨⟨some u', Set.mem_compl_singleton_iff.2 (by simp)⟩, fun p hp q hq => ?_⟩
          have hp_n : p ≠ none := Set.mem_compl_singleton_iff.1 hp
          have hq_n : q ≠ none := Set.mem_compl_singleton_iff.1 hq
          cases p with | none => exact (hp_n rfl).elim | some p' =>
          cases q with | none => exact (hq_n rfl).elim | some q' =>
          obtain ⟨pw, hpw, _⟩ := (isConnected_of_isTwoConnected hF2).2 p' (Set.mem_univ p') q' (Set.mem_univ q')
          let hom : F →g H := ⟨some, fun h => h⟩
          refine ⟨pw.map hom, (Walk.isPath_map_iff_of_injective (Option.some_injective S)).2 hpw,
            fun y hy => by
              have : y ∈ pw.support.map hom := by simpa [Walk.support_map] using hy
              rcases List.mem_map.1 this with ⟨_, _, rfl⟩
              exact Set.mem_compl_singleton_iff.2 (by simp)⟩
        | some x' =>
          have ht_ex : ∃ t : S, t ≠ x' ∧ (t = u' ∨ t = w' ∨ t = a') := by
            by_cases h1 : u' = x'
            · exact ⟨w', h1 ▸ huw'.symm, Or.inr (Or.inl rfl)⟩
            · exact ⟨u', h1, Or.inl rfl⟩
          obtain ⟨t, htx, ht_mem⟩ := ht_ex
          have hto_t : ∀ o : Option S, o ≠ some x' →
              HasPathIn H (({some x'}ᶜ : Set (Option S))) o (some t) := by
            intro o ho
            cases o with
            | none =>
              exact HasPathIn.of_adj (show H.Adj none (some t) by simp [H, addApex, ht_mem])
                (Set.mem_compl_singleton_iff.2 (by simp))
                (Set.mem_compl_singleton_iff.2 (by simp [htx]))
            | some o' =>
              have ho'_x : o' ≠ x' := fun h => ho (congrArg some h)
              by_cases hot : o' = t
              · subst hot; exact HasPathIn.refl (Set.mem_compl_singleton_iff.2 (by simp [htx]))
              · obtain ⟨pw, hpw, hpwS⟩ := (hF2.2 x').2 o' (Set.mem_compl_singleton_iff.2 ho'_x)
                  t (Set.mem_compl_singleton_iff.2 htx)
                let hom : F →g H := ⟨some, fun h => h⟩
                refine ⟨pw.map hom, (Walk.isPath_map_iff_of_injective (Option.some_injective S)).2 hpw, fun y hy => ?_⟩
                have : y ∈ pw.support.map hom := by simpa [Walk.support_map] using hy
                rcases List.mem_map.1 this with ⟨z, hz, rfl⟩
                exact Set.mem_compl_singleton_iff.2 fun h =>
                  (Set.mem_compl_singleton_iff.1 (hpwS z hz)) (Option.some.inj h)
          refine ⟨⟨none, Set.mem_compl_singleton_iff.2 (by simp)⟩, fun p hp q hq => ?_⟩
          exact (hto_t p (Set.mem_compl_singleton_iff.1 hp)).trans
            (hto_t q (Set.mem_compl_singleton_iff.1 hq)).symm
      have hcut : ∃ p q A B,
          p ≠ q ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
          p ∉ A ∧ q ∉ A ∧ p ∉ B ∧ q ∉ B ∧
          A ∪ B = (Finset.univ.erase p).erase q ∧
          ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b := by
        rcases exists_cut_of_not_isThreeConnected H (by rw [hH_card]; omega) hH3 with h | h | h
        · exfalso
          rcases h with ⟨A', B', ⟨a0, ha0⟩, ⟨b0, hb0⟩, hdisj', hun', hno'⟩
          obtain ⟨pw, _, _⟩ := (isConnected_of_isTwoConnected hH2).2 a0 (Set.mem_univ a0) b0 (Set.mem_univ b0)
          have hcross : ∀ {u0 v0 : Option S} (w0 : H.Walk u0 v0), u0 ∈ A' → v0 ∈ B' → False := by
            intro u0 v0 w0; induction w0 with
            | nil => intro h1 h2; exact Finset.disjoint_left.1 hdisj' h1 h2
            | @cons u0 m0 v0 hum rest ihw =>
              intro h1 h2
              have hm : m0 ∈ A' ∪ B' := hun' ▸ Finset.mem_univ m0
              rcases Finset.mem_union.1 hm with hA | hB
              · exact ihw hA h2
              · exact hno' u0 h1 m0 hB hum
          exact hcross pw ha0 hb0
        · exfalso
          rcases h with ⟨v0, A', B', ⟨a0, ha0⟩, ⟨b0, hb0⟩, hdisj', hva, hvb, hun', hno'⟩
          obtain ⟨pw, _, hpwS⟩ := (hH2.2 v0).2 a0 (Set.mem_compl_singleton_iff.2 fun h => hva (h ▸ ha0))
            b0 (Set.mem_compl_singleton_iff.2 fun h => hvb (h ▸ hb0))
          have hcross : ∀ {u0 w0 : Option S} (pw0 : H.Walk u0 w0),
              (∀ y ∈ pw0.support, y ∈ ({v0}ᶜ : Set (Option S))) → u0 ∈ A' → w0 ∈ B' → False := by
            intro u0 w0 pw0; induction pw0 with
            | nil => intro _ h1 h2; exact Finset.disjoint_left.1 hdisj' h1 h2
            | @cons u0 m0 w0 hum rest ihw =>
              intro hsub' h1 h2
              have hm_ne : m0 ≠ v0 := Set.mem_compl_singleton_iff.1 (hsub' m0 (by simp))
              have hm : m0 ∈ A' ∪ B' := hun' ▸ Finset.mem_erase.2 ⟨hm_ne, Finset.mem_univ m0⟩
              rcases Finset.mem_union.1 hm with hA | hB
              · exact ihw (fun y hy => hsub' y (List.mem_cons_of_mem u0 hy)) hA h2
              · exact hno' u0 h1 m0 hB hum
          exact hcross pw hpwS ha0 hb0
        · exact h
      obtain ⟨p, q, A, B, hpq, hAne, hBne, hAB, hpA, hqA, hpB, hqB, hun, hno⟩ := hcut
      -- `none ∉ {p, q}` because `F` is 2-connected!
      have hnp_none : p ≠ none := fun h => by
        subst h
        cases q with | none => exact hpq rfl | some q' =>
        rcases hAne with ⟨a0, ha0⟩; rcases hBne with ⟨b0, hb0⟩
        cases a0 with | none => exact hpA ha0 | some a' =>
        cases b0 with | none => exact hpB hb0 | some b' =>
        have hax : a' ≠ q' := fun heq => hqA (congrArg some heq ▸ ha0)
        have hbx : b' ≠ q' := fun heq => hqB (congrArg some heq ▸ hb0)
        obtain ⟨pw, _, hpwS⟩ := (hF2.2 q').2 a' (Set.mem_compl_singleton_iff.2 hax)
          b' (Set.mem_compl_singleton_iff.2 hbx)
        have hcross : ∀ {x0 y0 : S} (pw0 : F.Walk x0 y0),
            (∀ y ∈ pw0.support, y ∈ ({q'}ᶜ : Set S)) → some x0 ∈ A → some y0 ∈ B → False := by
          intro x0 y0 pw0; induction pw0 with
          | nil => intro _ h1 h2; exact Finset.disjoint_left.1 hAB h1 h2
          | @cons x0 m0 y0 hxm rest ihw =>
            intro hsub' h1 h2
            have hm_ne_q : m0 ≠ q' := Set.mem_compl_singleton_iff.1 (hsub' m0 (by simp))
            have hm : some m0 ∈ A ∪ B := by
              rw [hun]; exact Finset.mem_erase.2 ⟨fun h => hm_ne_q (Option.some.inj h),
                Finset.mem_erase.2 ⟨Option.some_ne_none m0, Finset.mem_univ _⟩⟩
            rcases Finset.mem_union.1 hm with hA | hB
            · exact ihw (fun y hy => hsub' y (List.mem_cons_of_mem x0 hy)) hA h2
            · exact hno (some x0) h1 (some m0) hB hxm
        exact hcross pw hpwS ha0 hb0
      have hnq_none : q ≠ none := fun h => by
        subst h
        cases p with | none => exact hpq rfl | some p' =>
        rcases hAne with ⟨a0, ha0⟩; rcases hBne with ⟨b0, hb0⟩
        cases a0 with | none => exact hqA ha0 | some a' =>
        cases b0 with | none => exact hqB hb0 | some b' =>
        have hax : a' ≠ p' := fun heq => hpA (congrArg some heq ▸ ha0)
        have hbx : b' ≠ p' := fun heq => hpB (congrArg some heq ▸ hb0)
        obtain ⟨pw, _, hpwS⟩ := (hF2.2 p').2 a' (Set.mem_compl_singleton_iff.2 hax)
          b' (Set.mem_compl_singleton_iff.2 hbx)
        have hcross : ∀ {x0 y0 : S} (pw0 : F.Walk x0 y0),
            (∀ y ∈ pw0.support, y ∈ ({p'}ᶜ : Set S)) → some x0 ∈ A → some y0 ∈ B → False := by
          intro x0 y0 pw0; induction pw0 with
          | nil => intro _ h1 h2; exact Finset.disjoint_left.1 hAB h1 h2
          | @cons x0 m0 y0 hxm rest ihw =>
            intro hsub' h1 h2
            have hm_ne_p : m0 ≠ p' := Set.mem_compl_singleton_iff.1 (hsub' m0 (by simp))
            have hm : some m0 ∈ A ∪ B := by
              rw [hun]; exact Finset.mem_erase.2 ⟨Option.some_ne_none m0,
                Finset.mem_erase.2 ⟨fun h => hm_ne_p (Option.some.inj h), Finset.mem_univ _⟩⟩
            rcases Finset.mem_union.1 hm with hA | hB
            · exact ihw (fun y hy => hsub' y (List.mem_cons_of_mem x0 hy)) hA h2
            · exact hno (some x0) h1 (some m0) hB hxm
        exact hcross pw hpwS ha0 hb0
      -- WLOG `none ∈ A` (else swap `A, B`).
      have hnone_mem : none ∈ A ∪ B := hun ▸ Finset.mem_erase.2 ⟨hnq_none.symm, Finset.mem_erase.2 ⟨hnp_none.symm, Finset.mem_univ none⟩⟩
      obtain ⟨A', B', hA'ne, hB'ne, hA'B', hpA', hqA', hpB', hqB', hun', hno', hnone_A'⟩ :
          ∃ A' B' : Finset (Option S), A'.Nonempty ∧ B'.Nonempty ∧ Disjoint A' B' ∧
            p ∉ A' ∧ q ∉ A' ∧ p ∉ B' ∧ q ∉ B' ∧
            A' ∪ B' = (Finset.univ.erase p).erase q ∧ (∀ x ∈ A', ∀ y ∈ B', ¬ H.Adj x y) ∧ none ∈ A' := by
        rcases Finset.mem_union.1 hnone_mem with hA | hB
        · exact ⟨A, B, hAne, hBne, hAB, hpA, hqA, hpB, hqB, hun, hno, hA⟩
        · exact ⟨B, A, hBne, hAne, hAB.symm, hpB, hqB, hpA, hqA, by rw [Finset.union_comm]; exact hun,
            fun x hx y hy hxy => hno y hy x hx hxy.symm, hB⟩
      let X : Finset (Option S) := A' ∪ {p, q}
      let Y : Finset (Option S) := B' ∪ {p, q}
      have hu_X : some u' ∈ X := by
        by_contra hnu
        have : some u' ∈ B' := by
          have hm : some u' ∈ A' ∪ B' := by
            rw [hun']; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => hnu (Finset.mem_union_right _ (by simp [h])),
                   fun h => hnu (Finset.mem_union_right _ (by simp [h]))⟩
          exact (Finset.mem_union.1 hm).resolve_left (fun h => hnu (Finset.mem_union_left _ h))
        exact hno' none hnone_A' (some u') this (Or.inl rfl)
      have hw_X : some w' ∈ X := by
        by_contra hnw
        have : some w' ∈ B' := by
          have hm : some w' ∈ A' ∪ B' := by
            rw [hun']; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => hnw (Finset.mem_union_right _ (by simp [h])),
                   fun h => hnw (Finset.mem_union_right _ (by simp [h]))⟩
          exact (Finset.mem_union.1 hm).resolve_left (fun h => hnw (Finset.mem_union_left _ h))
        exact hno' none hnone_A' (some w') this (Or.inr (Or.inl rfl))
      have ha_X : some a' ∈ X := by
        by_contra hna
        have : some a' ∈ B' := by
          have hm : some a' ∈ A' ∪ B' := by
            rw [hun']; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h => hna (Finset.mem_union_right _ (by simp [h])),
                   fun h => hna (Finset.mem_union_right _ (by simp [h]))⟩
          exact (Finset.mem_union.1 hm).resolve_left (fun h => hna (Finset.mem_union_left _ h))
        exact hno' none hnone_A' (some a') this (Or.inr (Or.inr rfl))
      have hX_ge4 : 4 ≤ X.card := by
        calc 4 = ({none, some u', some w', some a'} : Finset (Option S)).card := by simp [huw', hua', hwa']
          _ ≤ X.card := Finset.card_le_card (fun o ho => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ho
              rcases ho with rfl | rfl | rfl | rfl
              · exact Finset.mem_union_left _ hnone_A'
              · exact hu_X
              · exact hw_X
              · exact ha_X)
      have hB'_sub_K : ∀ o ∈ B', ∃ v : S, o = some v ∧ v.val ∈ K.erase a := fun o ho => by
        cases o with
        | none => exact (Finset.disjoint_left.1 hA'B' hnone_A' ho).elim
        | some v =>
          have hvu : v ≠ u' := fun h => by
            have hxu := hu_X; rw [← h] at hxu
            rcases Finset.mem_union.1 hxu with hA | hPQ
            · exact Finset.disjoint_left.1 hA'B' hA ho
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hPQ
              exact hPQ.elim (fun e => hpB' (e ▸ ho)) (fun e => hqB' (e ▸ ho))
          have hvw : v ≠ w' := fun h => by
            have hxw := hw_X; rw [← h] at hxw
            rcases Finset.mem_union.1 hxw with hA | hPQ
            · exact Finset.disjoint_left.1 hA'B' hA ho
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hPQ
              exact hPQ.elim (fun e => hpB' (e ▸ ho)) (fun e => hqB' (e ▸ ho))
          have hva : v ≠ a' := fun h => by
            have hxa := ha_X; rw [← h] at hxa
            rcases Finset.mem_union.1 hxa with hA | hPQ
            · exact Finset.disjoint_left.1 hA'B' hA ho
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hPQ
              exact hPQ.elim (fun e => hpB' (e ▸ ho)) (fun e => hqB' (e ▸ ho))
          refine ⟨v, rfl, Finset.mem_erase.2 ⟨fun h => hva (Subtype.ext h), ?_⟩⟩
          have hvS := v.property
          simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvS
          rcases hvS with h | h | h
          · exact h
          · exact (hvu (Subtype.ext h)).elim
          · exact (hvw (Subtype.ext h)).elim
      have hY_sub_S : ∀ o ∈ Y, ∃ v : S, o = some v := fun o ho => by
        rcases Finset.mem_union.1 ho with hB | hPQ
        · obtain ⟨v, hv, _⟩ := hB'_sub_K o hB; exact ⟨v, hv⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hPQ
          rcases hPQ with hp_eq | hq_eq
          · cases hpv : p with
            | none => exact (hnp_none hpv).elim
            | some v => exact ⟨v, hp_eq.trans hpv⟩
          · cases hqv : q with
            | none => exact (hnq_none hqv).elim
            | some v => exact ⟨v, hq_eq.trans hqv⟩
      have hY_ge4 : 4 ≤ Y.card := by
        rcases hB'ne with ⟨b0, hb0⟩
        obtain ⟨vb, rfl, hvbK⟩ := hB'_sub_K b0 hb0
        have h3n := hdegK vb.val hvbK
        have hcard_nb : 3 ≤ (H.neighborFinset (some vb)).card := by
          have : (G.neighborFinset vb.val ∩ S).card ≤ (H.neighborFinset (some vb)).card := by
            refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ S then some ⟨x, hx⟩ else none) ?_ ?_
            · intro x hx
              have hxS : x ∈ S := (Finset.mem_inter.1 (Finset.mem_coe.1 hx)).2
              simp only [hxS, ↓reduceDIte]
              exact Finset.mem_coe.2 ((SimpleGraph.mem_neighborFinset H (some vb) (some ⟨x, hxS⟩)).2
                ((SimpleGraph.mem_neighborFinset G vb.val x).1 (Finset.mem_inter.1 (Finset.mem_coe.1 hx)).1))
            · intro x₁ hx₁ x₂ hx₂ heq
              have h1 : x₁ ∈ S := (Finset.mem_inter.1 hx₁).2
              have h2 : x₂ ∈ S := (Finset.mem_inter.1 hx₂).2
              simp only [h1, h2, ↓reduceDIte] at heq
              exact congrArg Subtype.val (Option.some.inj heq)
          change 3 ≤ (G.neighborFinset vb.val ∩ S).card at h3n
          omega
        have hnb_Y : insert (some vb) (H.neighborFinset (some vb)) ⊆ Y := fun o ho => by
          rcases Finset.mem_insert.1 ho with rfl | hn
          · exact Finset.mem_union_left _ hb0
          · have hadj : H.Adj (some vb) o := (SimpleGraph.mem_neighborFinset H _ o).1 hn
            by_cases h1 : o = p; · exact Finset.mem_union_right _ (by simp [h1])
            by_cases h2 : o = q; · exact Finset.mem_union_right _ (by simp [h2])
            have hm : o ∈ A' ∪ B' := by rw [hun']; simp [h1, h2]
            exact Finset.mem_union_left _ ((Finset.mem_union.1 hm).resolve_left fun hA => hno' o hA (some vb) hb0 hadj.symm)
        calc 4 = 1 + 3 := rfl
          _ ≤ 1 + (H.neighborFinset (some vb)).card := by omega
          _ = (insert (some vb) (H.neighborFinset (some vb))).card := by
              rw [Finset.card_insert_of_notMem (by simp), add_comm]
          _ ≤ Y.card := Finset.card_le_card hnb_Y
      have hXY_un : X ∪ Y = Finset.univ := by
        ext o; simp only [X, Y, Finset.mem_union, Finset.mem_univ, iff_true]
        by_cases h1 : o = p; · exact Or.inl (Or.inr (by simp [h1]))
        by_cases h2 : o = q; · exact Or.inl (Or.inr (by simp [h2]))
        have hm : o ∈ A' ∪ B' := by rw [hun']; simp [h1, h2]
        rcases Finset.mem_union.1 hm with hA | hB
        · exact Or.inl (Or.inl hA)
        · exact Or.inr (Or.inl hB)
      have hXY_int : X ∩ Y = {p, q} := by
        ext o; simp only [X, Y, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2 | h2⟩
          · exact (Finset.disjoint_left.1 hA'B' h1 h2).elim
          · exact h2
          · exact h1
          · exact h1
        · intro h; exact ⟨Or.inr h, Or.inr h⟩
      have hcard_sum : X.card + Y.card = K.card + 5 := by
        have := Finset.card_union_add_card_inter X Y
        rw [hXY_un, Finset.card_univ, hH_card, hXY_int, Finset.card_pair hpq] at this; omega
      have he_sum : (edgesIn H X).card + (edgesIn H Y).card =
          2 * K.card + 4 + (if H.Adj p q then 1 else 0) := by
        have hcov : ∀ x y, H.Adj x y → (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) := fun x y hxy => by
          by_cases hx1 : x = p
          · by_cases hy1 : y ∈ X
            · exact Or.inl ⟨Finset.mem_union_right _ (by simp [hx1]), hy1⟩
            · exact Or.inr ⟨Finset.mem_union_right _ (by simp [hx1]),
                (Finset.mem_union.1 (hXY_un ▸ Finset.mem_univ y)).resolve_left hy1⟩
          by_cases hx2 : x = q
          · by_cases hy1 : y ∈ X
            · exact Or.inl ⟨Finset.mem_union_right _ (by simp [hx2]), hy1⟩
            · exact Or.inr ⟨Finset.mem_union_right _ (by simp [hx2]),
                (Finset.mem_union.1 (hXY_un ▸ Finset.mem_univ y)).resolve_left hy1⟩
          have hxm : x ∈ A' ∪ B' := by rw [hun']; simp [hx1, hx2]
          rcases Finset.mem_union.1 hxm with hxA | hxB
          · refine Or.inl ⟨Finset.mem_union_left _ hxA, ?_⟩
            by_cases hy1 : y = p; · exact Finset.mem_union_right _ (by simp [hy1])
            by_cases hy2 : y = q; · exact Finset.mem_union_right _ (by simp [hy2])
            exact Finset.mem_union_left _ ((Finset.mem_union.1 (by rw [hun']; simp [hy1, hy2])).resolve_right fun hyB => hno' x hxA y hyB hxy)
          · refine Or.inr ⟨Finset.mem_union_left _ hxB, ?_⟩
            by_cases hy1 : y = p; · exact Finset.mem_union_right _ (by simp [hy1])
            by_cases hy2 : y = q; · exact Finset.mem_union_right _ (by simp [hy2])
            exact Finset.mem_union_left _ ((Finset.mem_union.1 (by rw [hun']; simp [hy1, hy2])).resolve_left fun hyA => hno' y hyA x hxB hxy.symm)
        have h1 := card_edgesIn_union_eq H X Y hcov
        rw [hXY_un, edgesIn_univ, hXY_int, card_edgesIn_pair H hpq, hH_edges] at h1
        omega
      have hX_lt : X.card < K.card + 3 := by omega
      have hY_lt : Y.card < K.card + 3 := by omega
      have hY_ft : Fintype.card (Y : Set (Option S)) = Y.card := by
        change Fintype.card ↥Y = Y.card; exact Fintype.card_coe Y
      have hX_ft : Fintype.card (X : Set (Option S)) = X.card := by
        change Fintype.card ↥X = X.card; exact Fintype.card_coe X
      -- Embed `Y` directly into `S` (`none ∉ Y`)!
      have hY_to_S : (goodSet (H.induce (Y : Set (Option S)))).card ≤ (goodSet G ∩ S).card := by
        let emb : (Y : Set (Option S)) ↪ V :=
          ⟨fun o => o.val.elim a Subtype.val, fun o₁ o₂ h => by
            obtain ⟨v₁, hv₁⟩ := hY_sub_S o₁.val o₁.property
            obtain ⟨v₂, hv₂⟩ := hY_sub_S o₂.val o₂.property
            have : v₁.val = v₂.val := by simpa [hv₁, hv₂] using h
            exact Subtype.ext (by rw [hv₁, hv₂, Subtype.ext this])⟩
        let embHom : H.induce (Y : Set (Option S)) →g G :=
          ⟨emb, fun {x₁ x₂} hadj => by
            obtain ⟨u₁, hu₁⟩ := hY_sub_S x₁.val x₁.property
            obtain ⟨u₂, hu₂⟩ := hY_sub_S x₂.val x₂.property
            change H.Adj x₁.val x₂.val at hadj
            rw [hu₁, hu₂] at hadj
            change G.Adj (x₁.val.elim a Subtype.val) (x₂.val.elim a Subtype.val)
            rw [hu₁, hu₂]
            exact hadj⟩
        have hsub : (goodSet (H.induce (Y : Set (Option S)))).image emb ⊆ goodSet G ∩ S := by
          intro x hx; rcases Finset.mem_image.1 hx with ⟨o, ho, rfl⟩
          obtain ⟨v, hv⟩ := hY_sub_S o.val o.property
          have hgv : IsGoodVertex G (emb o) :=
            isGoodVertex_of_embedding embHom emb.injective ((mem_goodSet _ _).1 ho)
          have hemb_eq : emb o = v.val := by simp [emb, hv]
          exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgv, hemb_eq ▸ v.property⟩
        calc _ = ((goodSet (H.induce (Y : Set (Option S)))).image emb).card :=
              (Finset.card_image_of_injective _ emb.injective).symm
          _ ≤ (goodSet G ∩ S).card := Finset.card_le_card hsub
      -- Case 1: `e(Y) ≥ 2|Y| - 2` ⇒ 4 good vertices in `Y ⊆ S`!
      by_cases hYd : 2 * Y.card - 2 ≤ (edgesIn H Y).card
      · left
        have h4 := ih.1 (Y : Set (Option S)) (H.induce (Y : Set (Option S)))
          (by rw [hY_ft]; omega) (by rw [hY_ft]; exact hY_ge4)
          (by rw [card_edgeFinset_induce_eq_card_edgesIn, hY_ft]; exact hYd)
        exact h4.trans hY_to_S
      -- Case 2: `e(X) ≥ 2|X| - 1` ⇒ `X - none ⊆ S` has `≥ 2|X - none| - 2` edges ⇒ 4 good vertices in `S`!
      by_cases hXd : 2 * X.card - 1 ≤ (edgesIn H X).card
      · left
        let X0 : Finset (Option S) := X.erase none
        have hX0_ft : Fintype.card (X0 : Set (Option S)) = X0.card := by
          change Fintype.card ↥X0 = X0.card; exact Fintype.card_coe X0
        have hX0_c : X0.card = X.card - 1 := Finset.card_erase_of_mem (Finset.mem_union_left _ hnone_A')
        have hX0_e : (edgesIn H X0).card + 3 = (edgesIn H X).card := by
          have hdel := card_edgesIn_erase (H.induce (X : Set (Option S))) ⟨none, Finset.mem_union_left _ hnone_A'⟩
          have hd3 : (H.induce (X : Set (Option S))).degree ⟨none, Finset.mem_union_left _ hnone_A'⟩ = 3 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have : (H.induce (X : Set (Option S))).neighborFinset ⟨none, Finset.mem_union_left _ hnone_A'⟩ =
                {⟨some u', hu_X⟩, ⟨some w', hw_X⟩, ⟨some a', ha_X⟩} := by
              ext o; rw [SimpleGraph.mem_neighborFinset]
              change H.Adj none o.val ↔ _
              cases hval : o.val with
              | none =>
                simp only [H, addApex, false_iff, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => by have := congrArg Subtype.val h; simp [hval] at this,
                       fun h => by have := congrArg Subtype.val h; simp [hval] at this,
                       fun h => by have := congrArg Subtype.val h; simp [hval] at this⟩
              | some v =>
                simp only [H, addApex, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, hval,
                  Option.some.injEq]
            rw [this]; simp [huw', hua', hwa']
          have hX0_eq : (edgesIn (H.induce (X : Set (Option S)))
              (Finset.univ.erase ⟨none, Finset.mem_union_left _ hnone_A'⟩)).card = (edgesIn H X0).card := by
            refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
            · intro e he'; rw [mem_edgesIn] at he' ⊢
              induction e using Sym2.ind with | _ x y =>
              refine ⟨he'.1, fun z hz => ?_⟩
              change z ∈ s(x.val, y.val) at hz
              rw [Sym2.mem_iff] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 (he'.2 x (by simp))).1 (Subtype.ext h), x.property⟩
              · exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 (he'.2 y (by simp))).1 (Subtype.ext h), y.property⟩
            · intro e₁ _ e₂ _ h; exact Sym2.map.injective Subtype.val_injective h
            · intro e he'; rw [mem_edgesIn] at he'
              induction e using Sym2.ind with | _ x y =>
              have hx := Finset.mem_erase.1 (he'.2 x (by simp))
              have hy := Finset.mem_erase.1 (he'.2 y (by simp))
              refine ⟨s(⟨x, hx.2⟩, ⟨y, hy.2⟩), ?_, by simp⟩
              rw [mem_edgesIn]; exact ⟨he'.1, fun z hz => by
                simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl
                · exact Finset.mem_erase.2 ⟨fun h => hx.1 (congrArg Subtype.val h), Finset.mem_univ _⟩
                · exact Finset.mem_erase.2 ⟨fun h => hy.1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
          rw [card_edgeFinset_induce_eq_card_edgesIn, hd3, hX0_eq] at hdel; exact hdel
        have hX0_4 : 4 ≤ X0.card := by
          by_contra hlt4
          have hhi := twice_card_edgeFinset_le (H.induce (X0 : Set (Option S)))
          rw [card_edgeFinset_induce_eq_card_edgesIn, hX0_ft] at hhi
          have hc : X0.card = 3 := by omega
          rw [hc] at hhi; omega
        have hX0_to_S : (goodSet (H.induce (X0 : Set (Option S)))).card ≤ (goodSet G ∩ S).card := by
          have hsub_none : ∀ o ∈ X0, ∃ v : S, o = some v := fun o ho => by
            cases o with
            | none => exact ((Finset.mem_erase.1 ho).1 rfl).elim
            | some v => exact ⟨v, rfl⟩
          let emb : (X0 : Set (Option S)) ↪ V :=
            ⟨fun o => o.val.elim a Subtype.val, fun o₁ o₂ h => by
              obtain ⟨v₁, hv₁⟩ := hsub_none o₁.val o₁.property
              obtain ⟨v₂, hv₂⟩ := hsub_none o₂.val o₂.property
              have hv : v₁.val = v₂.val := by simpa [hv₁, hv₂] using h
              exact Subtype.ext (by rw [hv₁, hv₂, Subtype.ext hv])⟩
          let embHom : H.induce (X0 : Set (Option S)) →g G :=
            ⟨emb, fun {x₁ x₂} hadj => by
              obtain ⟨u₁, hu₁⟩ := hsub_none x₁.val x₁.property
              obtain ⟨u₂, hu₂⟩ := hsub_none x₂.val x₂.property
              change H.Adj x₁.val x₂.val at hadj; rw [hu₁, hu₂] at hadj
              change G.Adj (x₁.val.elim a Subtype.val) (x₂.val.elim a Subtype.val)
              rw [hu₁, hu₂]; exact hadj⟩
          have hsub : (goodSet (H.induce (X0 : Set (Option S)))).image emb ⊆ goodSet G ∩ S := by
            intro x hx; rcases Finset.mem_image.1 hx with ⟨o, ho, rfl⟩
            obtain ⟨v, hv⟩ := hsub_none o.val o.property
            have hgv : IsGoodVertex G (emb o) :=
              isGoodVertex_of_embedding embHom emb.injective ((mem_goodSet _ _).1 ho)
            have hemb_eq : emb o = v.val := by simp [emb, hv]
            exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgv, hemb_eq ▸ v.property⟩
          calc _ = ((goodSet (H.induce (X0 : Set (Option S)))).image emb).card :=
                (Finset.card_image_of_injective _ emb.injective).symm
            _ ≤ (goodSet G ∩ S).card := Finset.card_le_card hsub
        have h4 := ih.1 (X0 : Set (Option S)) (H.induce (X0 : Set (Option S)))
          (by rw [hX0_ft]; omega) (by rw [hX0_ft]; exact hX0_4)
          (by rw [card_edgeFinset_induce_eq_card_edgesIn, hX0_ft]; omega)
        exact h4.trans hX0_to_S
      -- Case 3: `e(X) ≥ 2|X| - 2` ⇒ `goodSet (H.induce X)` has size `≥ 4`, lifting directly into `H`!
      by_cases hXe2 : 2 * X.card - 2 ≤ (edgesIn H X).card
      · right
        have h4X : 4 ≤ (goodSet (H.induce (X : Set (Option S)))).card :=
          ih.1 (X : Set (Option S)) (H.induce (X : Set (Option S)))
            (by rw [hX_ft]; omega) (by rw [hX_ft]; exact hX_ge4)
            (by rw [card_edgeFinset_induce_eq_card_edgesIn, hX_ft]; exact hXe2)
        have h4H : 4 ≤ (goodSet H).card :=
          h4X.trans (card_goodSet_induce_le_inter.trans (Finset.card_le_card Finset.inter_subset_left))
        let gval : Option S → V := fun o => o.elim a Subtype.val
        refine ⟨?_, fun hsome => ?_⟩
        · have h1H : (goodSet H \ {none, some u', some w'}).Nonempty := Finset.card_pos.1 (by
            have hsd := Finset.card_sdiff_add_card_inter (goodSet H) ({none, some u', some w'} : Finset (Option S))
            have hle : (goodSet H ∩ {none, some u', some w'}).card ≤ 3 :=
              (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_three
            omega)
          rcases h1H with ⟨o, ho⟩
          rcases Finset.mem_sdiff.1 ho with ⟨hog, hon⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hon
          cases o with
          | none => exact (hon.1 rfl).elim
          | some v =>
            have hvK : v.val ∈ K := by
              have hvS := v.property
              simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvS
              rcases hvS with h | h | h
              · exact h
              · exact (hon.2.1 (congrArg some (Subtype.ext h))).elim
              · exact (hon.2.2 (congrArg some (Subtype.ext h))).elim
            exact Finset.card_pos.2 ⟨v.val, Finset.mem_inter.2
              ⟨(mem_goodSet G v.val).2 (hlift_K v hvK ((mem_goodSet H _).1 hog)), hvK⟩⟩
        · have h3S : 3 ≤ (goodSet H \ {none}).card := by
            have hsd := Finset.card_sdiff_add_card_inter (goodSet H) ({none} : Finset (Option S))
            have hle : (goodSet H ∩ {none}).card ≤ 1 := by
              calc _ ≤ ({none} : Finset (Option S)).card := Finset.card_le_card Finset.inter_subset_right
                _ = 1 := by simp
            omega
          let T : Finset (Option S) := goodSet H \ {none}
          have hinj : Set.InjOn gval (T : Set (Option S)) := by
            intro o₁ h₁ o₂ h₂ heq
            have hn1 : o₁ ≠ none := fun h => by
              have := (Finset.mem_sdiff.1 (Finset.mem_coe.1 h₁)).2; simp [h] at this
            have hn2 : o₂ ≠ none := fun h => by
              have := (Finset.mem_sdiff.1 (Finset.mem_coe.1 h₂)).2; simp [h] at this
            cases o₁ with | none => exact (hn1 rfl).elim | some v₁ =>
            cases o₂ with | none => exact (hn2 rfl).elim | some v₂ =>
            exact congrArg some (Subtype.ext heq)
          have hsub : T.image gval ⊆ goodSet G ∩ S := by
            intro x hx; rcases Finset.mem_image.1 hx with ⟨o, ho, rfl⟩
            have hm := Finset.mem_sdiff.1 ho
            cases o with
            | none => exact (hm.2 (Finset.mem_singleton_self none)).elim
            | some v =>
              refine Finset.mem_inter.2 ⟨(mem_goodSet G v.val).2 ?_, v.property⟩
              by_cases hvu : v = u'
              · exact hlift_uw hsome v (Or.inl hvu) ((mem_goodSet H _).1 hm.1)
              by_cases hvw : v = w'
              · exact hlift_uw hsome v (Or.inr hvw) ((mem_goodSet H _).1 hm.1)
              have hvK : v.val ∈ K := by
                have hvS := v.property
                simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvS
                rcases hvS with h | h | h
                · exact h
                · exact (hvu (Subtype.ext h)).elim
                · exact (hvw (Subtype.ext h)).elim
              exact hlift_K v hvK ((mem_goodSet H _).1 hm.1)
          calc 3 ≤ T.card := h3S
            _ = (T.image gval).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (goodSet G ∩ S).card := Finset.card_le_card hsub
      -- Remaining tight case: `e(X) = 2|X| - 3`, `e(Y) = 2|Y| - 3`, and `¬ H.Adj p q`.
      have hnpq : ¬ H.Adj p q := fun hpq_adj => by
        simp [hpq_adj] at he_sum; omega
      have hYe_eq : (edgesIn H Y).card = 2 * Y.card - 3 := by
        simp [hnpq] at he_sum; omega
      have hXe_ge : 2 * X.card - 3 ≤ (edgesIn H X).card := by
        simp [hnpq] at he_sum; omega
      -- Helper: if `H.induce Y` is disconnected, one component gives `4` good vertices in `S`.
      have hY_conn_or_left : HasPathIn H (Y : Set (Option S)) p q ∨ 4 ≤ (goodSet G ∩ S).card := by
        by_cases hpqY : HasPathIn H (Y : Set (Option S)) p q
        · exact Or.inl hpqY
        · right
          let YG : SimpleGraph (Y : Set (Option S)) := H.induce (Y : Set (Option S))
          have hnotc : ¬ IsConnectedSet YG ((Finset.univ : Finset (Y : Set (Option S))) : Set (Y : Set (Option S))) := by
            intro hc
            obtain ⟨pw, hpw, _⟩ := hc.2 ⟨p, Finset.mem_union_right _ (by simp)⟩ (by simp)
              ⟨q, Finset.mem_union_right _ (by simp)⟩ (by simp)
            let homY : YG →g H := ⟨Subtype.val, fun h => h⟩
            exact hpqY ⟨pw.map homY, (Walk.isPath_map_iff_of_injective Subtype.val_injective).2 hpw,
              fun y hy => by
                have : y ∈ pw.support.map homY := by simpa [Walk.support_map] using hy
                rcases List.mem_map.1 this with ⟨z, _, rfl⟩; exact z.property⟩
          obtain ⟨Y₁, Y₂, h1ne, h2ne, h12, hunY, hnoY⟩ :=
            partition_of_not_isConnectedSet YG Finset.univ (Finset.card_pos.1 (by rw [Finset.card_univ, hY_ft]; omega)) hnotc
          have hcovY : ∀ x y, YG.Adj x y → (x ∈ Y₁ ∧ y ∈ Y₁) ∨ (x ∈ Y₂ ∧ y ∈ Y₂) := fun x y hxy => by
            rcases Finset.mem_union.1 (hunY ▸ Finset.mem_univ x) with hx1 | hx2 <;>
            rcases Finset.mem_union.1 (hunY ▸ Finset.mem_univ y) with hy1 | hy2
            · exact Or.inl ⟨hx1, hy1⟩
            · exact (hnoY x hx1 y hy2 hxy).elim
            · exact (hnoY y hy1 x hx2 hxy.symm).elim
            · exact Or.inr ⟨hx2, hy2⟩
          have he_s := card_edgesIn_union_eq YG Y₁ Y₂ hcovY
          rw [hunY, edgesIn_univ, Finset.disjoint_iff_inter_eq_empty.1 h12,
              card_edgeFinset_induce_eq_card_edgesIn, hYe_eq] at he_s
          have he_emp : (edgesIn YG ∅).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e he'; rw [mem_edgesIn] at he'
            induction e using Sym2.ind with | _ x _ => exact Finset.notMem_empty x (he'.2 x (by simp))
          rw [he_emp] at he_s
          have hc_s : Y₁.card + Y₂.card = Y.card := by
            have := Finset.card_union_of_disjoint h12; rw [hunY, Finset.card_univ, hY_ft] at this; exact this.symm
          have h1p : 1 ≤ Y₁.card := Finset.card_pos.2 h1ne
          have h2p : 1 ≤ Y₂.card := Finset.card_pos.2 h2ne
          have hsb : ∀ Z : Finset (Y : Set (Option S)), 1 ≤ Z.card → Z.card ≤ 3 →
              (edgesIn YG Z).card ≤ Z.card * (Z.card - 1) / 2 := fun Z _ _ => by
            have hi := twice_card_edgeFinset_le (YG.induce (Z : Set (Y : Set (Option S))))
            have hcZ : Fintype.card (Z : Set (Y : Set (Option S))) = Z.card := by
              change Fintype.card ↥Z = Z.card; exact Fintype.card_coe Z
            rw [card_edgeFinset_induce_eq_card_edgesIn, hcZ] at hi; omega
          have hside : ∀ Z : Finset (Y : Set (Option S)), 4 ≤ Z.card → Z.card < Y.card →
              2 * Z.card - 2 ≤ (edgesIn YG Z).card → 4 ≤ (goodSet G ∩ S).card :=
            fun Z hZ4 hZlt hZe => by
              have hcZ : Fintype.card (Z : Set (Y : Set (Option S))) = Z.card := by
                change Fintype.card ↥Z = Z.card; exact Fintype.card_coe Z
              have h4 := ih.1 (Z : Set (Y : Set (Option S))) (YG.induce (Z : Set (Y : Set (Option S))))
                (by rw [hcZ]; omega) (by rw [hcZ]; exact hZ4)
                (by rw [card_edgeFinset_induce_eq_card_edgesIn, hcZ]; exact hZe)
              calc 4 ≤ (goodSet (YG.induce (Z : Set _))).card := h4
                _ ≤ (goodSet YG ∩ Z).card := card_goodSet_induce_le_inter
                _ ≤ (goodSet YG).card := Finset.card_le_card Finset.inter_subset_left
                _ ≤ (goodSet G ∩ S).card := hY_to_S
          by_cases h1e : 2 * Y₁.card - 2 ≤ (edgesIn YG Y₁).card ∧ 4 ≤ Y₁.card
          · exact hside Y₁ h1e.2 (by omega) h1e.1
          · have h2_dense : 4 ≤ Y₂.card ∧ 2 * Y₂.card - 2 ≤ (edgesIn YG Y₂).card := by
              have h1le : (edgesIn YG Y₁).card ≤ if Y₁.card = 1 then 0 else 2 * Y₁.card - 3 := by
                split_ifs with h1
                · have := hsb Y₁ h1p (by omega); rw [h1] at this; omega
                · by_cases h4 : 4 ≤ Y₁.card
                  · omega
                  · have hb := hsb Y₁ h1p (by omega)
                    have : Y₁.card = 2 ∨ Y₁.card = 3 := by omega
                    rcases this with hc | hc <;> rw [hc] at hb ⊢ <;> omega
              have h2e : 2 * Y₂.card - 2 ≤ (edgesIn YG Y₂).card := by
                split_ifs at h1le with h1 <;> omega
              have h24 : 4 ≤ Y₂.card := by
                by_contra hlt4; have hb := hsb Y₂ h2p (by omega)
                have : Y₂.card = 1 ∨ Y₂.card = 2 ∨ Y₂.card = 3 := by omega
                rcases this with hc | hc | hc
                · rw [hc] at hb
                  have h1_4 : 4 ≤ Y₁.card := by
                    by_contra hlt1
                    have hb1 := hsb Y₁ h1p (by omega)
                    have : Y₁.card = 3 := by omega
                    rw [this] at hb1; omega
                  exact h1e ⟨by omega, h1_4⟩
                · rw [hc] at hb h2e; omega
                · rw [hc] at hb h2e; omega
              exact ⟨h24, h2e⟩
            exact hside Y₂ h2_dense.1 (by omega) h2_dense.2
      -- Helper: lift a subset of `H` avoiding `none` directly into `goodSet G ∩ S`.
      have hX_sub_to_S : ∀ Z : Finset (Option S), none ∉ Z → Z.card ≤ K.card + 2 →
          4 ≤ Z.card → 2 * Z.card - 2 ≤ (edgesIn H Z).card → 4 ≤ (goodSet G ∩ S).card :=
        fun Z hnZ hZlt hZ4 hZe => by
          have hcZ : Fintype.card (Z : Set (Option S)) = Z.card := by
            change Fintype.card ↥Z = Z.card; exact Fintype.card_coe Z
          have h4 := ih.1 (Z : Set (Option S)) (H.induce (Z : Set (Option S)))
            (by rw [hcZ]; omega) (by rw [hcZ]; exact hZ4)
            (by rw [card_edgeFinset_induce_eq_card_edgesIn, hcZ]; exact hZe)
          have hsub_none : ∀ o ∈ Z, ∃ v : S, o = some v := fun o ho => by
            cases o with | none => exact (hnZ ho).elim | some v => exact ⟨v, rfl⟩
          let emb : (Z : Set (Option S)) ↪ V :=
            ⟨fun o => o.val.elim a Subtype.val, fun o₁ o₂ h => by
              obtain ⟨v₁, hv₁⟩ := hsub_none o₁.val o₁.property
              obtain ⟨v₂, hv₂⟩ := hsub_none o₂.val o₂.property
              have hv : v₁.val = v₂.val := by simpa [hv₁, hv₂] using h
              exact Subtype.ext (by rw [hv₁, hv₂, Subtype.ext hv])⟩
          let embHom : H.induce (Z : Set (Option S)) →g G :=
            ⟨emb, fun {x₁ x₂} hadj => by
              obtain ⟨u₁, hu₁⟩ := hsub_none x₁.val x₁.property
              obtain ⟨u₂, hu₂⟩ := hsub_none x₂.val x₂.property
              change H.Adj x₁.val x₂.val at hadj; rw [hu₁, hu₂] at hadj
              change G.Adj (x₁.val.elim a Subtype.val) (x₂.val.elim a Subtype.val)
              rw [hu₁, hu₂]; exact hadj⟩
          have hsub : (goodSet (H.induce (Z : Set (Option S)))).image emb ⊆ goodSet G ∩ S := by
            intro x hx; rcases Finset.mem_image.1 hx with ⟨o, ho, rfl⟩
            obtain ⟨v, hv⟩ := hsub_none o.val o.property
            have hgv : IsGoodVertex G (emb o) :=
              isGoodVertex_of_embedding embHom emb.injective ((mem_goodSet _ _).1 ho)
            have hemb_eq : emb o = v.val := by simp [emb, hv]
            exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgv, hemb_eq ▸ v.property⟩
          calc 4 ≤ (goodSet (H.induce (Z : Set (Option S)))).card := h4
            _ = ((goodSet (H.induce (Z : Set (Option S)))).image emb).card :=
                (Finset.card_image_of_injective _ emb.injective).symm
            _ ≤ (goodSet G ∩ S).card := Finset.card_le_card hsub
      -- Helper: if `H.induce X` is disconnected, either `X₁ - none` or `X₂` gives `4` good vertices in `S`.
      have hX_conn_or_left : HasPathIn H (X : Set (Option S)) p q ∨ 4 ≤ (goodSet G ∩ S).card := by
        by_cases hpqX : HasPathIn H (X : Set (Option S)) p q
        · exact Or.inl hpqX
        · right
          let XG : SimpleGraph (X : Set (Option S)) := H.induce (X : Set (Option S))
          have hnotc : ¬ IsConnectedSet XG ((Finset.univ : Finset (X : Set (Option S))) : Set (X : Set (Option S))) := by
            intro hc
            obtain ⟨pw, hpw, _⟩ := hc.2 ⟨p, Finset.mem_union_right _ (by simp)⟩ (by simp)
              ⟨q, Finset.mem_union_right _ (by simp)⟩ (by simp)
            let homX : XG →g H := ⟨Subtype.val, fun h => h⟩
            exact hpqX ⟨pw.map homX, (Walk.isPath_map_iff_of_injective Subtype.val_injective).2 hpw,
              fun y hy => by
                have : y ∈ pw.support.map homX := by simpa [Walk.support_map] using hy
                rcases List.mem_map.1 this with ⟨z, _, rfl⟩; exact z.property⟩
          obtain ⟨X₁, X₂, h1ne, h2ne, h12, hunX, hnoX⟩ :=
            partition_of_not_isConnectedSet XG Finset.univ (Finset.card_pos.1 (by rw [Finset.card_univ, hX_ft]; omega)) hnotc
          have hnX : none ∈ X := Finset.mem_union_left _ hnone_A'
          obtain ⟨X1, X2, h1n, h2n, h12', hunX', hnoX', hn_in_1⟩ :
              ∃ X1 X2 : Finset (X : Set (Option S)), X1.Nonempty ∧ X2.Nonempty ∧ Disjoint X1 X2 ∧
                X1 ∪ X2 = Finset.univ ∧ (∀ x ∈ X1, ∀ y ∈ X2, ¬ XG.Adj x y) ∧ ⟨none, hnX⟩ ∈ X1 := by
            rcases Finset.mem_union.1 (hunX ▸ Finset.mem_univ (⟨none, hnX⟩ : X)) with h1 | h2
            · exact ⟨X₁, X₂, h1ne, h2ne, h12, hunX, hnoX, h1⟩
            · exact ⟨X₂, X₁, h2ne, h1ne, h12.symm, by rw [Finset.union_comm]; exact hunX,
                fun x hx y hy hxy => hnoX y hy x hx hxy.symm, h2⟩
          have hcovX : ∀ x y, XG.Adj x y → (x ∈ X1 ∧ y ∈ X1) ∨ (x ∈ X2 ∧ y ∈ X2) := fun x y hxy => by
            rcases Finset.mem_union.1 (hunX' ▸ Finset.mem_univ x) with hx1 | hx2 <;>
            rcases Finset.mem_union.1 (hunX' ▸ Finset.mem_univ y) with hy1 | hy2
            · exact Or.inl ⟨hx1, hy1⟩
            · exact (hnoX' x hx1 y hy2 hxy).elim
            · exact (hnoX' y hy1 x hx2 hxy.symm).elim
            · exact Or.inr ⟨hx2, hy2⟩
          have he_s := card_edgesIn_union_eq XG X1 X2 hcovX
          have he_emp : (edgesIn XG ∅).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e he'; rw [mem_edgesIn] at he'
            induction e using Sym2.ind with | _ x _ => exact Finset.notMem_empty x (he'.2 x (by simp))
          rw [hunX', edgesIn_univ, Finset.disjoint_iff_inter_eq_empty.1 h12', he_emp,
              card_edgeFinset_induce_eq_card_edgesIn] at he_s
          have hc_s : X1.card + X2.card = X.card := by
            have := Finset.card_union_of_disjoint h12'; rw [hunX', Finset.card_univ, hX_ft] at this; exact this.symm
          have hdeg_n : XG.degree ⟨none, hnX⟩ = 3 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have : XG.neighborFinset ⟨none, hnX⟩ = {⟨some u', hu_X⟩, ⟨some w', hw_X⟩, ⟨some a', ha_X⟩} := by
              ext o; rw [SimpleGraph.mem_neighborFinset]; change H.Adj none o.val ↔ _
              cases hval : o.val with
              | none =>
                simp only [H, addApex, false_iff, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => by have := congrArg Subtype.val h; simp [hval] at this,
                       fun h => by have := congrArg Subtype.val h; simp [hval] at this,
                       fun h => by have := congrArg Subtype.val h; simp [hval] at this⟩
              | some v =>
                simp only [H, addApex, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, hval,
                  Option.some.injEq]
            rw [this]; simp [huw', hua', hwa']
          have hX1_ge4 : 4 ≤ X1.card := by
            have hnb : insert (⟨none, hnX⟩ : X) (XG.neighborFinset ⟨none, hnX⟩) ⊆ X1 := fun o ho => by
              rcases Finset.mem_insert.1 ho with rfl | hm
              · exact hn_in_1
              · exact (Finset.mem_union.1 (hunX' ▸ Finset.mem_univ o)).resolve_right fun h2 =>
                  hnoX' ⟨none, hnX⟩ hn_in_1 o h2 ((SimpleGraph.mem_neighborFinset XG _ o).1 hm)
            calc 4 = 1 + 3 := rfl
              _ = (insert (⟨none, hnX⟩ : X) (XG.neighborFinset ⟨none, hnX⟩)).card := by
                  rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, hdeg_n]
              _ ≤ X1.card := Finset.card_le_card hnb
          have h2p : 1 ≤ X2.card := Finset.card_pos.2 h2n
          have hsb : ∀ Z : Finset (X : Set (Option S)), 1 ≤ Z.card → Z.card ≤ 3 →
              (edgesIn XG Z).card ≤ Z.card * (Z.card - 1) / 2 := fun Z _ _ => by
            have hi := twice_card_edgeFinset_le (XG.induce (Z : Set _))
            have hcZ : Fintype.card (Z : Set (X : Set (Option S))) = Z.card := by
              change Fintype.card ↥Z = Z.card; exact Fintype.card_coe Z
            rw [card_edgeFinset_induce_eq_card_edgesIn, hcZ] at hi; omega
          have hlift_X : ∀ Z : Finset (X : Set (Option S)),
              (⟨none, hnX⟩ : X) ∉ Z → 4 ≤ Z.card → 2 * Z.card - 2 ≤ (edgesIn XG Z).card →
              4 ≤ (goodSet G ∩ S).card := fun Z hnz hZ4 hZe => by
            let Z' : Finset (Option S) := Z.image Subtype.val
            have hnZ' : none ∉ Z' := fun h => by
              rcases Finset.mem_image.1 h with ⟨o, ho, hv⟩
              exact hnz (by have : o = ⟨none, hnX⟩ := Subtype.ext hv; exact this ▸ ho)
            have hZ'c : Z'.card = Z.card := Finset.card_image_of_injective _ Subtype.val_injective
            have hZ'e : (edgesIn H Z').card = (edgesIn XG Z).card := by
              refine (Finset.card_bij (fun e _ => e.map Subtype.val) ?_
                (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h) ?_).symm
              · intro e he'; rw [mem_edgesIn] at he' ⊢
                induction e using Sym2.ind with | _ x y =>
                refine ⟨he'.1, fun z hz => ?_⟩
                change z ∈ s(x.val, y.val) at hz
                rw [Sym2.mem_iff] at hz
                rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem _ (he'.2 _ (by simp))
              · intro e he'; rw [mem_edgesIn] at he'
                induction e using Sym2.ind with | _ x y =>
                rcases Finset.mem_image.1 (he'.2 x (by simp)) with ⟨x', hx', rfl⟩
                rcases Finset.mem_image.1 (he'.2 y (by simp)) with ⟨y', hy', rfl⟩
                refine ⟨s(x', y'), (mem_edgesIn _ _ _).2 ⟨he'.1, fun z hz => by
                  simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩, by simp⟩
            exact hX_sub_to_S Z' hnZ' (by have := Finset.card_le_univ Z; rw [hX_ft] at this; omega)
              (by omega) (by omega)
          by_cases h2d : 4 ≤ X2.card ∧ 2 * X2.card - 2 ≤ (edgesIn XG X2).card
          · exact hlift_X X2 (fun h => Finset.disjoint_left.1 h12' hn_in_1 h) h2d.1 h2d.2
          · -- Then `e(X1) ≥ 2|X1| - 1`, so `X1.erase none` has `≥ 2|X1.erase none| - 2` edges!
            have h1_ge : 2 * X1.card - 1 ≤ (edgesIn XG X1).card := by
              by_cases h4 : 4 ≤ X2.card
              · omega
              · have hb := hsb X2 h2p (by omega)
                have : X2.card = 1 ∨ X2.card = 2 ∨ X2.card = 3 := by omega
                rcases this with hc | hc | hc <;> rw [hc] at hb hc_s <;> omega
            let X10 : Finset (X : Set (Option S)) := X1.erase ⟨none, hnX⟩
            have hX10_c : X10.card = X1.card - 1 := Finset.card_erase_of_mem hn_in_1
            have hX10_e : (edgesIn XG X10).card + 3 = (edgesIn XG X1).card := by
              have hdel := card_edgesIn_erase (XG.induce (X1 : Set _)) ⟨⟨none, hnX⟩, hn_in_1⟩
              have hd3 : (XG.induce (X1 : Set _)).degree ⟨⟨none, hnX⟩, hn_in_1⟩ = 3 := by
                rw [← SimpleGraph.card_neighborFinset_eq_degree]
                have hnb_in : ∀ o : X, XG.Adj ⟨none, hnX⟩ o → o ∈ X1 := fun o ha =>
                  (Finset.mem_union.1 (hunX' ▸ Finset.mem_univ o)).resolve_right fun h2 =>
                    hnoX' ⟨none, hnX⟩ hn_in_1 o h2 ha
                have h1u : (⟨some u', hu_X⟩ : X) ∈ X1 := hnb_in _ (Or.inl rfl)
                have h1w : (⟨some w', hw_X⟩ : X) ∈ X1 := hnb_in _ (Or.inr (Or.inl rfl))
                have h1a : (⟨some a', ha_X⟩ : X) ∈ X1 := hnb_in _ (Or.inr (Or.inr rfl))
                have : (XG.induce (X1 : Set _)).neighborFinset ⟨⟨none, hnX⟩, hn_in_1⟩ =
                    {⟨⟨some u', hu_X⟩, h1u⟩, ⟨⟨some w', hw_X⟩, h1w⟩, ⟨⟨some a', ha_X⟩, h1a⟩} := by
                  ext o; rw [SimpleGraph.mem_neighborFinset]; change H.Adj none o.val.val ↔ _
                  cases hval : o.val.val with
                  | none =>
                    simp only [H, addApex, false_iff, Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨fun h => by have := congrArg (fun t => t.val.val) h; simp [hval] at this,
                           fun h => by have := congrArg (fun t => t.val.val) h; simp [hval] at this,
                           fun h => by have := congrArg (fun t => t.val.val) h; simp [hval] at this⟩
                  | some v =>
                    simp only [H, addApex, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, hval,
                      Option.some.injEq]
                rw [this]; simp [huw', hua', hwa']
              have hEq : (edgesIn (XG.induce (X1 : Set _)) (Finset.univ.erase ⟨⟨none, hnX⟩, hn_in_1⟩)).card =
                  (edgesIn XG X10).card := by
                refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_
                  (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h) ?_
                · intro e he'; rw [mem_edgesIn] at he' ⊢
                  induction e using Sym2.ind with | _ x y =>
                  refine ⟨he'.1, fun z hz => ?_⟩
                  change z ∈ s(x.val, y.val) at hz
                  rw [Sym2.mem_iff] at hz
                  rcases hz with rfl | rfl
                  · exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 (he'.2 x (by simp))).1 (Subtype.ext h), x.property⟩
                  · exact Finset.mem_erase.2 ⟨fun h => (Finset.mem_erase.1 (he'.2 y (by simp))).1 (Subtype.ext h), y.property⟩
                · intro e he'; rw [mem_edgesIn] at he'
                  induction e using Sym2.ind with | _ x y =>
                  have hx := Finset.mem_erase.1 (he'.2 x (by simp))
                  have hy := Finset.mem_erase.1 (he'.2 y (by simp))
                  refine ⟨s(⟨x, hx.2⟩, ⟨y, hy.2⟩), (mem_edgesIn _ _ _).2 ⟨he'.1, fun z hz => by
                    simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl
                    · exact Finset.mem_erase.2 ⟨fun h => hx.1 (congrArg Subtype.val h), Finset.mem_univ _⟩
                    · exact Finset.mem_erase.2 ⟨fun h => hy.1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩, by simp⟩
              rw [card_edgeFinset_induce_eq_card_edgesIn, hd3, hEq] at hdel; exact hdel
            have hX10_4 : 4 ≤ X10.card := by
              by_contra hlt4
              have hhi := twice_card_edgeFinset_le (XG.induce (X10 : Set _))
              have hcX10 : Fintype.card (X10 : Set (X : Set (Option S))) = X10.card := by
                change Fintype.card ↥X10 = X10.card; exact Fintype.card_coe X10
              rw [card_edgeFinset_induce_eq_card_edgesIn, hcX10] at hhi
              have hc : X10.card = 3 := by omega
              rw [hc] at hhi; omega
            exact hlift_X X10 (Finset.notMem_erase _ _) hX10_4 (by omega)
      rcases hY_conn_or_left with hpqY | hleft
      · rcases hX_conn_or_left with hpqX | hleft
        · right
          -- Both `H[X]` and `H[Y]` connect `p` to `q`!
          -- 1. `H[Y] + pq` has `≥ 2|Y| - 2` edges ⇒ 2 good vertices in `B' ⊆ K.erase a`!
          let YG : SimpleGraph (Y : Set (Option S)) := H.induce (Y : Set (Option S))
          let pY : Y := ⟨p, Finset.mem_union_right _ (by simp)⟩
          let qY : Y := ⟨q, Finset.mem_union_right _ (by simp)⟩
          let Y' : SimpleGraph (Y : Set (Option S)) := addEdge YG pY qY
          have hY'_e : 2 * Y.card - 2 ≤ Y'.edgeFinset.card := by
            have hadd := card_edgeSet_ncard_addEdge YG (a := pY) (b := qY) (fun h => hpq (congrArg Subtype.val h)) hnpq
            have hY'_eq : Y'.edgeFinset.card = (edgesIn H Y).card + 1 := by
              rw [← ncard_edgeSet_eq_card_edgeFinset]
              change (addEdge YG pY qY).edgeSet.ncard = (edgesIn H Y).card + 1
              rw [hadd, ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_induce_eq_card_edgesIn]
            omega
          have h4Y : 4 ≤ (goodSet Y').card :=
            ih.1 (Y : Set (Option S)) Y' (by rw [hY_ft]; omega)
              (by rw [hY_ft]; exact hY_ge4)
              (by rw [hY_ft]; exact hY'_e)
          have h2Y : 2 ≤ (goodSet Y' \ {pY, qY}).card := by
            have hsd := Finset.card_sdiff_add_card_inter (goodSet Y') ({pY, qY} : Finset Y)
            have hle : (goodSet Y' ∩ {pY, qY}).card ≤ 2 :=
              (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
            omega
          -- Build a `p → q` path in `G` avoiding `B'` (lift `hpqX` from `H[X]` by replacing `none` with `r_xy`)!
          obtain ⟨pv, hpv⟩ : ∃ pv : S, p = some pv := by
            cases p with | none => exact (hnp_none rfl).elim | some v => exact ⟨v, rfl⟩
          obtain ⟨qv, hqv⟩ : ∃ qv : S, q = some qv := by
            cases q with | none => exact (hnq_none rfl).elim | some v => exact ⟨v, rfl⟩
          obtain ⟨rPQ, hrPQ_p, hrPQ_int⟩ : ∃ rPQ : G.Walk pv.val qv.val, rPQ.IsPath ∧
              ∀ x ∈ rPQ.support, ∀ y : Y, x = (y.val.elim a Subtype.val) → y = pY ∨ y = qY := by
            obtain ⟨pw, hpw, hpwX⟩ := hpqX
            let pw_p : H.Walk (some pv) (some qv) := pw.copy hpv hqv
            have hpw_p : pw_p.IsPath := by simpa [pw_p] using hpw
            have hpw_pX : ∀ z ∈ pw_p.support, z ∈ X := fun z hz => hpwX z (by simpa [pw_p] using hz)
            let homG : F →g G := ⟨Subtype.val, fun h => h⟩
            by_cases hnone_pw : none ∈ pw_p.support
            · let t₁ : H.Walk (some pv) none := pw_p.takeUntil none hnone_pw
              let t₂ : H.Walk none (some qv) := pw_p.dropUntil none hnone_pw
              have hnd_sp : (t₁.support ++ t₂.support.tail).Nodup := by
                have hts := congrArg Walk.support (Walk.take_spec pw_p hnone_pw)
                rw [Walk.support_append] at hts
                exact hts.symm ▸ hpw_p.support_nodup
              have hspec_t : ∀ z ∈ t₁.support, z ∈ t₂.support.tail → False :=
                fun z hz1 hz2 => (List.nodup_append.1 hnd_sp).2.2 z hz1 z hz2 rfl
              cases h1r : t₁.reverse with
              | @cons _ ox _ hnx rest₁ =>
                cases ox with
                | none => exact (H.loopless.irrefl none hnx).elim
                | some x₁ =>
                  cases h2 : t₂ with
                  | @cons _ oy _ hny rest₂ =>
                    cases oy with
                    | none => exact (H.loopless.irrefl none hny).elim
                    | some y₁ =>
                      have hne_xy : x₁ ≠ y₁ := fun heq => by
                        have hx1 : some x₁ ∈ t₁.support := by
                          rw [← List.mem_reverse, ← Walk.support_reverse, h1r]; simp
                        have hy2 : some y₁ ∈ t₂.support.tail := by
                          rw [h2]; simp
                        exact hspec_t (some x₁) hx1 (heq ▸ hy2)
                      have hnn1 : none ∉ rest₁.reverse.support := fun hm => by
                        have hnd1 : (t₁.reverse).IsPath := (hpw_p.takeUntil hnone_pw).reverse
                        rw [h1r, Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hnd1
                        exact hnd1.1 (by simpa [Walk.support_reverse] using hm)
                      have hnn2 : none ∉ rest₂.support := fun hm => by
                        have hnd2 : t₂.IsPath := hpw_p.dropUntil hnone_pw
                        rw [h2, Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hnd2
                        exact hnd2.1 hm
                      obtain ⟨q₁0, hq1s, _, _, hq1p, _⟩ := exists_dropNoneWalk (G := F) (H := H) (fun _ _ h => h) rest₁.reverse hnn1
                      obtain ⟨q₂0, hq2s, _, _, hq2p, _⟩ := exists_dropNoneWalk (G := F) (H := H) (fun _ _ h => h) rest₂ hnn2
                      have hq1_path : (q₁0.map homG).IsPath :=
                        (Walk.isPath_map_iff_of_injective Subtype.val_injective).2 (hq1p (by
                          have hnd1 : (t₁.reverse).IsPath := (hpw_p.takeUntil hnone_pw).reverse
                          rw [h1r, Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hnd1
                          exact (Walk.isPath_def _).2 (by simpa [Walk.support_reverse] using hnd1.2)))
                      have hq2_path : (q₂0.map homG).IsPath :=
                        (Walk.isPath_map_iff_of_injective Subtype.val_injective).2 (hq2p (by
                          have hnd2 : t₂.IsPath := hpw_p.dropUntil hnone_pw
                          rw [h2, Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hnd2
                          exact (Walk.isPath_def _).2 hnd2.2))
                      have hq1_in_t1 : ∀ z ∈ q₁0.support, some z ∈ t₁.support := fun z hz => by
                        have : some z ∈ rest₁.reverse.support := by rw [← hq1s]; exact List.mem_map_of_mem hz
                        rw [Walk.support_reverse, List.mem_reverse] at this
                        rw [← List.mem_reverse, ← Walk.support_reverse, h1r]; exact List.mem_cons_of_mem none this
                      have hq2_in_t2 : ∀ z ∈ q₂0.support, some z ∈ t₂.support.tail := fun z hz => by
                        have : some z ∈ rest₂.support := by rw [← hq2s]; exact List.mem_map_of_mem hz
                        rw [h2]; exact this
                      have hq1_disj_q2 : ∀ z ∈ (q₁0.map homG).support, z ∈ (q₂0.map homG).support → False :=
                        fun z hz1 hz2 => by
                          rw [Walk.support_map] at hz1 hz2
                          rcases List.mem_map.1 hz1 with ⟨v1, hv1, rfl⟩
                          rcases List.mem_map.1 hz2 with ⟨v2, hv2, heq⟩
                          exact hspec_t (some v1) (hq1_in_t1 v1 hv1) (Subtype.ext heq ▸ hq2_in_t2 v2 hv2)
                      obtain ⟨rmid, hrmid_p, _, hrmid_i⟩ := hpaths x₁ y₁ hne_xy hnx hny
                      let q1G : G.Walk pv.val x₁.val := q₁0.map homG
                      let q2G : G.Walk y₁.val qv.val := q₂0.map homG
                      have htail_p : (rmid.append q2G).IsPath :=
                        isPath_append_of_inter hrmid_p hq2_path (fun z hzr hzq => by
                          change z ∈ (q₂0.map homG).support at hzq
                          rw [Walk.support_map] at hzq
                          rcases List.mem_map.1 hzq with ⟨v2, hv2, rfl⟩
                          rcases hrmid_i v2.val hzr v2 rfl with h1 | h2
                          · exact (hq1_disj_q2 v2.val (by
                              rw [Walk.support_map]; exact List.mem_map.2 ⟨x₁, Walk.end_mem_support q₁0, congrArg Subtype.val h1.symm⟩)
                              (by rw [Walk.support_map]; exact List.mem_map_of_mem hv2)).elim
                          · exact congrArg Subtype.val h2)
                      have hfull_p : (q1G.append (rmid.append q2G)).IsPath :=
                        isPath_append_of_inter hq1_path htail_p (fun z hz1 hzt => by
                          rcases (mem_support_append_iff rmid q2G z).1 hzt with hzr | hz2
                          · change z ∈ (q₁0.map homG).support at hz1
                            rw [Walk.support_map] at hz1
                            rcases List.mem_map.1 hz1 with ⟨v1, hv1, rfl⟩
                            rcases hrmid_i v1.val hzr v1 rfl with h1 | h2
                            · exact congrArg Subtype.val h1
                            · exact (hq1_disj_q2 v1.val (by rw [Walk.support_map]; exact List.mem_map_of_mem hv1)
                                (by rw [Walk.support_map]; exact List.mem_map.2 ⟨y₁, Walk.start_mem_support q₂0, congrArg Subtype.val h2.symm⟩)).elim
                          · exact (hq1_disj_q2 z hz1 hz2).elim)
                      refine ⟨q1G.append (rmid.append q2G), hfull_p, fun z hz y hy => ?_⟩
                      obtain ⟨yv, hyv⟩ := hY_sub_S y.val y.property
                      have hzy : z = yv.val := by simpa [hyv] using hy
                      have hmem_X : some yv ∈ X := by
                        rcases (mem_support_append_iff q1G (rmid.append q2G) z).1 hz with hz1 | hzt
                        · change z ∈ (q₁0.map homG).support at hz1
                          rw [Walk.support_map] at hz1
                          rcases List.mem_map.1 hz1 with ⟨v1, hv1, heq⟩
                          have hv1eq : v1 = yv := Subtype.ext (heq.trans hzy)
                          exact hpw_pX (some yv) (Walk.support_takeUntil_subset_support pw_p hnone_pw (hv1eq ▸ hq1_in_t1 v1 hv1))
                        · rcases (mem_support_append_iff rmid q2G z).1 hzt with hzr | hz2
                          · rcases hrmid_i z hzr yv hzy with h1 | h2'
                            · rw [h1]
                              exact hpw_pX (some x₁) (Walk.support_takeUntil_subset_support pw_p hnone_pw
                                (by rw [← List.mem_reverse, ← Walk.support_reverse, h1r]; simp))
                            · rw [h2']
                              exact hpw_pX (some y₁) (Walk.support_dropUntil_subset_support pw_p hnone_pw
                                (show some y₁ ∈ t₂.support by rw [h2]; simp))
                          · change z ∈ (q₂0.map homG).support at hz2
                            rw [Walk.support_map] at hz2
                            rcases List.mem_map.1 hz2 with ⟨v2, hv2, heq⟩
                            have hv2eq : v2 = yv := Subtype.ext (heq.trans hzy)
                            exact hpw_pX (some yv) (Walk.support_dropUntil_subset_support pw_p hnone_pw
                              (List.mem_of_mem_tail (hv2eq ▸ hq2_in_t2 v2 hv2)))
                      have hmem_int : some yv ∈ X ∩ Y := Finset.mem_inter.2 ⟨hmem_X, hyv ▸ y.property⟩
                      rw [hXY_int] at hmem_int
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_int
                      rcases hmem_int with h1 | h2'
                      · exact Or.inl (Subtype.ext (hyv.trans h1))
                      · exact Or.inr (Subtype.ext (hyv.trans h2'))
            · obtain ⟨q0, hqs0, _, _, hqp0, _⟩ := exists_dropNoneWalk (G := F) (H := H) (fun _ _ h => h) pw_p hnone_pw
              refine ⟨q0.map homG, (Walk.isPath_map_iff_of_injective Subtype.val_injective).2 (hqp0 hpw_p), ?_⟩
              intro x hx y hy
              have hx' : x ∈ q0.support.map homG := by simpa [Walk.support_map] using hx
              rcases List.mem_map.1 hx' with ⟨xv, hxv, rfl⟩
              have hxv_X : some xv ∈ X := hpw_pX (some xv) (by rw [← hqs0]; exact List.mem_map_of_mem hxv)
              obtain ⟨yv, hyv⟩ := hY_sub_S y.val y.property
              have heq_y : y.val = some xv := by
                have hval_eq : xv.val = yv.val := by
                  change xv.val = y.val.elim a Subtype.val at hy
                  rw [hyv] at hy; exact hy
                rw [hyv, Subtype.ext hval_eq]
              have hmem_int : some xv ∈ X ∩ Y := Finset.mem_inter.2 ⟨hxv_X, heq_y ▸ y.property⟩
              rw [hXY_int] at hmem_int
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_int
              rcases hmem_int with h1 | h2
              · exact Or.inl (Subtype.ext (heq_y.trans h1))
              · exact Or.inr (Subtype.ext (heq_y.trans h2))
          -- Now lift `goodSet Y' \ {pY, qY}` into `goodSet G ∩ K`!
          let embY : Y ↪ V :=
            ⟨fun o => o.val.elim a Subtype.val, fun o₁ o₂ h => by
              obtain ⟨v₁, hv₁⟩ := hY_sub_S o₁.val o₁.property
              obtain ⟨v₂, hv₂⟩ := hY_sub_S o₂.val o₂.property
              have hv12 : v₁ = v₂ := Subtype.ext (by simpa [hv₁, hv₂] using h)
              exact Subtype.ext (by rw [hv₁, hv₂, hv12])⟩
          have hsub_K : (goodSet Y' \ {pY, qY}).image embY ⊆ goodSet G ∩ K := by
            intro x hx; rcases Finset.mem_image.1 hx with ⟨o, ho, rfl⟩
            rcases Finset.mem_sdiff.1 ho with ⟨hog, hon⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hon
            have hoB : o.val ∈ B' := (Finset.mem_union.1 o.property).resolve_right fun h => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at h
              exact h.elim (fun e => hon.1 (Subtype.ext e)) (fun e => hon.2 (Subtype.ext e))
            obtain ⟨vo, hvo, hvoK⟩ := hB'_sub_K o.val hoB
            have hgv : IsGoodVertex G (embY o) := by
              have hp_eq : pv.val = embY pY := by change pv.val = p.elim a Subtype.val; rw [hpv]; rfl
              have hq_eq : qv.val = embY qY := by change qv.val = q.elim a Subtype.val; rw [hqv]; rfl
              refine isGoodVertex_replace_edge embY (a := pY) (b := qY) (v := o) ?_
                (fun h => hpq (congrArg Subtype.val h)) ((mem_goodSet Y' o).1 hog) hon.1 hon.2
                (rPQ.copy hp_eq hq_eq)
                (by rw [Walk.isPath_def, Walk.support_copy]; exact hrPQ_p.support_nodup)
                (fun z hz y hy => hrPQ_int z (by rwa [Walk.support_copy] at hz) y hy)
              intro x₁ x₂ hxy hne
              rcases addEdge_adj.1 hxy with h0 | ⟨hpair, _⟩
              · obtain ⟨u₁, hu₁⟩ := hY_sub_S x₁.val x₁.property
                obtain ⟨u₂, hu₂⟩ := hY_sub_S x₂.val x₂.property
                change H.Adj x₁.val x₂.val at h0; rw [hu₁, hu₂] at h0
                change G.Adj (x₁.val.elim a Subtype.val) (x₂.val.elim a Subtype.val)
                rw [hu₁, hu₂]; exact h0
              · exfalso; apply hne; rw [Sym2.eq_iff]; exact hpair
            refine Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgv, ?_⟩
            have hemb_eq : embY o = vo.val := by change o.val.elim a Subtype.val = vo.val; rw [hvo]; rfl
            rw [hemb_eq]; exact Finset.mem_of_mem_erase hvoK
          have h2K : 2 ≤ (goodSet G ∩ K).card := by
            calc 2 ≤ (goodSet Y' \ {pY, qY}).card := h2Y
              _ = ((goodSet Y' \ {pY, qY}).image embY).card := (Finset.card_image_of_injective _ embY.injective).symm
              _ ≤ (goodSet G ∩ K).card := Finset.card_le_card hsub_K
          refine ⟨Nat.le_trans (by decide) h2K, fun hsome => ?_⟩
          -- For `hopt_uw.isSome`: `H[X] + pq` gives `≥ 1` good vertex in `A' \ {none}`, disjoint from `B'`!
          let XG : SimpleGraph (X : Set (Option S)) := H.induce (X : Set (Option S))
          let pX : X := ⟨p, Finset.mem_union_right _ (by simp)⟩
          let qX : X := ⟨q, Finset.mem_union_right _ (by simp)⟩
          let X' : SimpleGraph (X : Set (Option S)) := addEdge XG pX qX
          have hX'_e : 2 * X.card - 2 ≤ X'.edgeFinset.card := by
            have hadd := card_edgeSet_ncard_addEdge XG (a := pX) (b := qX) (fun h => hpq (congrArg Subtype.val h)) hnpq
            have hX'_eq : X'.edgeFinset.card = (edgesIn H X).card + 1 := by
              rw [← ncard_edgeSet_eq_card_edgeFinset]
              change (addEdge XG pX qX).edgeSet.ncard = (edgesIn H X).card + 1
              rw [hadd, ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_induce_eq_card_edgesIn]
            omega
          have h4X : 4 ≤ (goodSet X').card :=
            ih.1 (X : Set (Option S)) X' (by rw [hX_ft]; omega)
              (by rw [hX_ft]; exact hX_ge4)
              (by rw [hX_ft]; exact hX'_e)
          let nX : X := ⟨none, Finset.mem_union_left _ hnone_A'⟩
          have h1X : (goodSet X' \ {nX, pX, qX}).Nonempty := Finset.card_pos.1 (by
            have hsd := Finset.card_sdiff_add_card_inter (goodSet X') ({nX, pX, qX} : Finset X)
            have hle : (goodSet X' ∩ {nX, pX, qX}).card ≤ 3 :=
              (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_three
            omega)
          rcases h1X with ⟨x0, hx0⟩
          rcases Finset.mem_sdiff.1 hx0 with ⟨hx0g, hx0n⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx0n
          obtain ⟨rY, hrY_p, hrY_S⟩ := hpqY
          have hgvH : IsGoodVertex H x0.val := by
            let embX : X ↪ Option S := ⟨Subtype.val, Subtype.val_injective⟩
            refine isGoodVertex_replace_edge embX (a := pX) (b := qX) (v := x0) ?_
              (fun h => hpq (congrArg Subtype.val h)) ((mem_goodSet X' x0).1 hx0g) hx0n.2.1 hx0n.2.2
              rY hrY_p (fun z hz y hy => by
                have hmem : y.val ∈ X ∩ Y := Finset.mem_inter.2 ⟨y.property, by
                  have hyz : y.val = z := hy.symm
                  exact hyz ▸ hrY_S z hz⟩
                rw [hXY_int] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                exact hmem.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e)))
            intro x₁ x₂ hxy hne
            rcases addEdge_adj.1 hxy with h0 | ⟨hpair, _⟩
            · exact h0
            · exfalso; apply hne; rw [Sym2.eq_iff]; exact hpair
          cases hxv : x0.val with
          | none => exact (hx0n.1 (Subtype.ext hxv)).elim
          | some vx =>
            have hgv_vx : IsGoodVertex G vx.val := by
              by_cases h1 : vx = u'; · exact hlift_uw hsome vx (Or.inl h1) (hxv ▸ hgvH)
              by_cases h2 : vx = w'; · exact hlift_uw hsome vx (Or.inr h2) (hxv ▸ hgvH)
              have hvK : vx.val ∈ K := by
                have := vx.property
                simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with h | h | h
                · exact h
                · exact (h1 (Subtype.ext h)).elim
                · exact (h2 (Subtype.ext h)).elim
              exact hlift_K vx hvK (hxv ▸ hgvH)
            have hvx_not_B : vx.val ∉ ((goodSet Y' \ {pY, qY}).image embY) := fun hm => by
              rcases Finset.mem_image.1 hm with ⟨yo, hyo, hyeq⟩
              rcases Finset.mem_sdiff.1 hyo with ⟨_, hyon⟩
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyon
              have hyB : yo.val ∈ B' := (Finset.mem_union.1 yo.property).resolve_right fun h => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                exact h.elim (fun e => hyon.1 (Subtype.ext e)) (fun e => hyon.2 (Subtype.ext e))
              obtain ⟨vy, hvy, _⟩ := hB'_sub_K yo.val hyB
              have : vy = vx := Subtype.ext (by
                change yo.val.elim a Subtype.val = vx.val at hyeq
                rw [hvy] at hyeq; exact hyeq)
              have hxA : some vx ∈ A' := (Finset.mem_union.1 (hxv ▸ x0.property)).resolve_right fun h => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                exact h.elim (fun e => hx0n.2.1 (Subtype.ext (hxv.trans e)))
                  (fun e => hx0n.2.2 (Subtype.ext (hxv.trans e)))
              have hvy' : some vx ∈ B' := by rwa [hvy, this] at hyB
              exact Finset.disjoint_left.1 hA'B' hxA hvy'
            have hsub3 : insert vx.val ((goodSet Y' \ {pY, qY}).image embY) ⊆ goodSet G ∩ S := by
              intro z hz; rcases Finset.mem_insert.1 hz with rfl | hm
              · exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 hgv_vx, vx.property⟩
              · rcases Finset.mem_inter.1 (hsub_K hm) with ⟨hg, hK⟩
                exact Finset.mem_inter.2 ⟨hg, Finset.mem_union_left _ hK⟩
            calc 3 = 1 + 2 := rfl
              _ ≤ 1 + ((goodSet Y' \ {pY, qY}).image embY).card := by
                  rw [Finset.card_image_of_injective _ embY.injective]; omega
              _ = (insert vx.val ((goodSet Y' \ {pY, qY}).image embY)).card := by
                  rw [Finset.card_insert_of_notMem hvx_not_B]; omega
              _ ≤ (goodSet G ∩ S).card := Finset.card_le_card hsub3
        · exact Or.inl hleft
      · exact Or.inl hleft
  · -- `F` is NOT 2-connected! Apply `dense_piece_of_not_isTwoConnected`!
    left
    have hS_ft : Fintype.card (S : Set V) = K.card + 2 := by
      change Fintype.card ↥S = K.card + 2
      rw [Fintype.card_coe, hSc]
    have hF4 : 4 ≤ Fintype.card (S : Set V) := by rw [hS_ft]; omega
    obtain ⟨X, hX4, hX_lt, hXe⟩ := dense_piece_of_not_isTwoConnected hF4
      (by rw [hS_ft, heF']; omega) hF2
    have hX_ft : Fintype.card (X : Set S) = X.card := by
      change Fintype.card ↥X = X.card
      exact Fintype.card_coe X
    have hX_good := ih.1 (X : Set S) (F.induce (X : Set S))
      (by rw [hX_ft]; rw [hS_ft] at hX_lt; omega)
      (by rw [hX_ft]; exact hX4)
      (by rw [card_edgeFinset_induce_eq_card_edgesIn, hX_ft]; exact hXe)
    calc 4 ≤ (goodSet (F.induce (X : Set S))).card := hX_good
      _ ≤ (goodSet F ∩ X).card := card_goodSet_induce_le_inter
      _ ≤ (goodSet F).card := Finset.card_le_card Finset.inter_subset_left
      _ ≤ (goodSet G ∩ S).card := card_goodSet_induce_le_inter

/-- Core `dᵢ = 1, mᵢ ≥ 2, ¬ G.Adj u w` lemma: if `e(K ∪ {u, w}) = 2|K|`, and either
* `¬ G.Adj w a` with internally disjoint paths `r_uw : u → w` and `r_wa : w → a`, or
* `¬ G.Adj u a` with internally disjoint paths `r_uw : u → w` and `r_ua : u → a`,
all avoiding `K \ {a}` internally, then `∃ v ∈ K \ {a}, IsGoodVertex G v`. -/
lemma exists_good_in_K_of_d1_nonadj {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHyp n)
    {K : Finset V} {u w a : V} (huw : u ≠ w) (huK : u ∉ K) (hwK : w ∉ K) (haK : a ∈ K)
    (hm2 : 2 ≤ K.card) (hlt : K.card + 2 < n)
    (hnadj_uw : ¬ G.Adj u w)
    (heF : (edgesIn G (K ∪ {u, w})).card = 2 * K.card)
    (hbranch :
      (¬ G.Adj w a ∧
        ∃ (r₁ : G.Walk u w) (r₂ : G.Walk w a),
          r₁.IsPath ∧ r₂.IsPath ∧
          (∀ x ∈ r₁.support, x ∈ K ∪ {u, w} → x = u ∨ x = w) ∧
          (∀ x ∈ r₂.support, x ∈ K ∪ {u, w} → x = w ∨ x = a) ∧
          (∀ x ∈ r₁.support, x ∈ r₂.support → x = w)) ∨
      (¬ G.Adj u a ∧
        ∃ (r₁ : G.Walk w u) (r₂ : G.Walk u a),
          r₁.IsPath ∧ r₂.IsPath ∧
          (∀ x ∈ r₁.support, x ∈ K ∪ {u, w} → x = w ∨ x = u) ∧
          (∀ x ∈ r₂.support, x ∈ K ∪ {u, w} → x = u ∨ x = a) ∧
          (∀ x ∈ r₁.support, x ∈ r₂.support → x = u))) :
    ∃ v ∈ K.erase a, IsGoodVertex G v := by
  classical
  have aux : ∀ {u' w' : V}, u' ≠ w' → u' ∉ K → w' ∉ K → ¬ G.Adj u' w' →
      (edgesIn G (K ∪ {u', w'})).card = 2 * K.card →
      ¬ G.Adj w' a →
      ∀ (r₁ : G.Walk u' w') (r₂ : G.Walk w' a),
        r₁.IsPath → r₂.IsPath →
        (∀ x ∈ r₁.support, x ∈ K ∪ {u', w'} → x = u' ∨ x = w') →
        (∀ x ∈ r₂.support, x ∈ K ∪ {u', w'} → x = w' ∨ x = a) →
        (∀ x ∈ r₁.support, x ∈ r₂.support → x = w') →
        ∃ v ∈ K.erase a, IsGoodVertex G v := by
    intro u' w' huw' huK' hwK' hnuw he' hnwa r₁ r₂ hr₁ hr₂ hr₁_i hr₂_i hr12
    let S : Finset V := K ∪ {u', w'}
    have hSc : S.card = K.card + 2 := by
      rw [Finset.card_union_of_disjoint (by simp [huK', hwK']), Finset.card_pair huw']
    have huS : u' ∈ S := Finset.mem_union_right K (by simp)
    have hwS : w' ∈ S := Finset.mem_union_right K (by simp)
    have haS : a ∈ S := Finset.mem_union_left {u', w'} haK
    let u0 : S := ⟨u', huS⟩; let w0 : S := ⟨w', hwS⟩; let a0 : S := ⟨a, haS⟩
    let F : SimpleGraph (S : Set V) := G.induce (S : Set V)
    let F' : SimpleGraph (S : Set V) := addEdge (addEdge F u0 w0) w0 a0
    have hwa' : w' ≠ a := fun h => hwK' (h ▸ haK)
    have heF' : F'.edgeFinset.card = 2 * S.card - 2 := by
      have h1 : (addEdge F u0 w0).edgeSet.ncard = F.edgeSet.ncard + 1 :=
        card_edgeSet_ncard_addEdge F (fun h => huw' (congrArg Subtype.val h)) hnuw
      have h2 : F'.edgeSet.ncard = (addEdge F u0 w0).edgeSet.ncard + 1 :=
        card_edgeSet_ncard_addEdge (addEdge F u0 w0) (fun h => hwa' (congrArg Subtype.val h)) (by
          rw [addEdge_adj]; rintro (h | ⟨hpair, _⟩)
          · exact hnwa h
          · rcases hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · exact huw' (congrArg Subtype.val h1').symm
            · have heq : u' = a := (congrArg Subtype.val h2').symm
              exact huK' (heq ▸ haK))
      rw [← ncard_edgeSet_eq_card_edgeFinset, h2, h1, ncard_edgeSet_eq_card_edgeFinset,
          card_edgeFinset_induce_eq_card_edgesIn, he', hSc]; omega
    have hSc_ft : Fintype.card (S : Set V) = K.card + 2 := by
      change Fintype.card ↥S = K.card + 2
      rw [Fintype.card_coe, hSc]
    have h4 : 4 ≤ (goodSet F').card :=
      ih.1 (S : Set V) F' (by rw [hSc_ft]; exact hlt)
        (by rw [hSc_ft]; omega)
        (by rw [hSc_ft, heF', hSc])
    have hdiff : (goodSet F' \ {u0, w0, a0}).Nonempty := Finset.card_pos.1 (by
      have hsd := Finset.card_sdiff_add_card_inter (goodSet F') ({u0, w0, a0} : Finset S)
      have hle : (goodSet F' ∩ {u0, w0, a0}).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_three
      omega)
    rcases hdiff with ⟨v, hv⟩
    rcases Finset.mem_sdiff.1 hv with ⟨hvg, hvn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvn
    have hvK : v.val ∈ K := by
      have hvS : v.val ∈ K ∪ {u', w'} := v.property
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvS
      rcases hvS with h | h | h
      · exact h
      · exact (hvn.1 (Subtype.ext h)).elim
      · exact (hvn.2.1 (Subtype.ext h)).elim
    have hgv : IsGoodVertex G v.val := by
      let embS : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      refine isGoodVertex_replace_two_edges_share embS
        (a := u0) (b := w0) (c := a0) (v := v) ?_
        (fun h => huw' (congrArg Subtype.val h))
        (fun h => hwa' (congrArg Subtype.val h))
        ((mem_goodSet F' v).1 hvg) hvn.1 hvn.2.1 hvn.2.2
        r₁ hr₁ (fun x hx y hy => by
          rcases hr₁_i x hx (hy ▸ y.property) with h | h
          · exact Or.inl (Subtype.ext (hy.symm.trans h))
          · exact Or.inr (Subtype.ext (hy.symm.trans h)))
        r₂ hr₂ (fun x hx y hy => by
          rcases hr₂_i x hx (hy ▸ y.property) with h | h
          · exact Or.inl (Subtype.ext (hy.symm.trans h))
          · exact Or.inr (Subtype.ext (hy.symm.trans h)))
        hr12
      intro x y hxy hne1 hne2
      rcases addEdge_adj.1 hxy with h | ⟨hp, _⟩
      · rcases addEdge_adj.1 h with h0 | ⟨hp, _⟩
        · exact h0
        · exfalso; apply hne1; rw [Sym2.eq_iff]; exact hp
      · exfalso; apply hne2; rw [Sym2.eq_iff]; exact hp
    exact ⟨v.val, Finset.mem_erase.2 ⟨fun h => hvn.2.2 (Subtype.ext h), hvK⟩, hgv⟩
  rcases hbranch with ⟨hnwa, r₁, r₂, hr₁, hr₂, hr₁i, hr₂i, hr12⟩ |
                      ⟨hnua, r₁, r₂, hr₁, hr₂, hr₁i, hr₂i, hr12⟩
  · exact aux huw huK hwK hnadj_uw heF hnwa r₁ r₂ hr₁ hr₂ hr₁i hr₂i hr12
  · exact aux huw.symm hwK huK (fun h => hnadj_uw h.symm)
      (by rwa [show ({w, u} : Finset V) = {u, w} by ext x; simp [or_comm]])
      hnua r₁ r₂ hr₁ hr₂
      (fun x hx hxS => hr₁i x hx (by rwa [show ({u, w} : Finset V) = {w, u} by ext y; simp [or_comm]]))
      (fun x hx hxS => hr₂i x hx (by rwa [show ({u, w} : Finset V) = {w, u} by ext y; simp [or_comm]]))
      hr12

/-- For `dᵢ = 0, mᵢ ≥ 2, ¬ G.Adj u w`: adding edge `u - w` to `G[K ∪ {u, w}]` gives `≥ 4` good
vertices by `ih.1`, and replacing `u - w` by an external path `r : u → w` lifts at least `2`
distinct good vertices inside `K`. -/
lemma two_good_in_K_of_d0_nonadj {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHyp n)
    {K : Finset V} {u w : V} (huw : u ≠ w) (huK : u ∉ K) (hwK : w ∉ K)
    (hm2 : 2 ≤ K.card) (hlt : K.card + 2 < n)
    (hnadj_uw : ¬ G.Adj u w)
    (heF : (edgesIn G (K ∪ {u, w})).card = 2 * K.card + 1)
    (r : G.Walk u w) (hr : r.IsPath)
    (hr_int : ∀ x ∈ r.support, x ∈ K ∪ {u, w} → x = u ∨ x = w) :
    2 ≤ (goodSet G ∩ K).card := by
  classical
  let S : Finset V := K ∪ {u, w}
  have hSc : S.card = K.card + 2 := by
    rw [Finset.card_union_of_disjoint (by simp [huK, hwK]), Finset.card_pair huw]
  have hS_ft : Fintype.card (S : Set V) = K.card + 2 := by
    change Fintype.card ↥S = K.card + 2; rw [Fintype.card_coe, hSc]
  have huS : u ∈ S := Finset.mem_union_right K (by simp)
  have hwS : w ∈ S := Finset.mem_union_right K (by simp)
  let u0 : S := ⟨u, huS⟩
  let w0 : S := ⟨w, hwS⟩
  let F : SimpleGraph (S : Set V) := G.induce (S : Set V)
  let F' : SimpleGraph (S : Set V) := addEdge F u0 w0
  have heF' : F'.edgeFinset.card = 2 * S.card - 2 := by
    have h1 := card_edgeSet_ncard_addEdge F (a := u0) (b := w0)
      (fun h => huw (congrArg Subtype.val h)) hnadj_uw
    rw [← ncard_edgeSet_eq_card_edgeFinset, h1, ncard_edgeSet_eq_card_edgeFinset,
        card_edgeFinset_induce_eq_card_edgesIn, heF, hSc]
    omega
  have h4 : 4 ≤ (goodSet F').card :=
    ih.1 (S : Set V) F' (by rw [hS_ft]; exact hlt) (by rw [hS_ft]; omega)
      (by rw [hS_ft, heF', hSc])
  have h2 : 2 ≤ (goodSet F' \ {u0, w0}).card := by
    have hsd := Finset.card_sdiff_add_card_inter (goodSet F') ({u0, w0} : Finset S)
    have hle : (goodSet F' ∩ {u0, w0}).card ≤ 2 :=
      (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
    omega
  let embS : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hsub : (goodSet F' \ {u0, w0}).image embS ⊆ goodSet G ∩ K := by
    intro x hx; rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
    rcases Finset.mem_sdiff.1 hv with ⟨hvg, hvn⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvn
    have hvK : v.val ∈ K := by
      have hvS : v.val ∈ K ∪ {u, w} := v.property
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvS
      rcases hvS with h | h | h
      · exact h
      · exact (hvn.1 (Subtype.ext h)).elim
      · exact (hvn.2 (Subtype.ext h)).elim
    have hgv : IsGoodVertex G v.val :=
      isGoodVertex_replace_edge embS (a := u0) (b := w0) (v := v)
        (fun x₁ x₂ hxy hne => by
          rcases addEdge_adj.1 hxy with h0 | ⟨hp, _⟩
          · exact h0
          · exfalso; apply hne; rw [Sym2.eq_iff]; exact hp)
        (fun h => huw (congrArg Subtype.val h)) ((mem_goodSet F' v).1 hvg) hvn.1 hvn.2
        r hr (fun z hz y hy => by
          rcases hr_int z hz (hy ▸ y.property) with h | h
          · exact Or.inl (Subtype.ext (hy.symm.trans h))
          · exact Or.inr (Subtype.ext (hy.symm.trans h)))
    exact Finset.mem_inter.2 ⟨(mem_goodSet G v.val).2 hgv, hvK⟩
  calc 2 ≤ (goodSet F' \ {u0, w0}).card := h2
    _ = ((goodSet F' \ {u0, w0}).image embS).card := (Finset.card_image_of_injective _ embS.injective).symm
    _ ≤ (goodSet G ∩ K).card := Finset.card_le_card hsub

end Erdos916Proofs
