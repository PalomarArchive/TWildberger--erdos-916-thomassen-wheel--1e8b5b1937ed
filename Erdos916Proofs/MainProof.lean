/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos916Proofs.BranchLemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Thomassen's Theorem (Erdős Problem #916): Main Strong Induction

Completes the unconditional proof of `Erdos916.erdos_916` (Thomassen 1974, *Arch. Math.* 25,
210–215) in stock Mathlib with `0` `sorry`, `0` custom axioms, and `0` `native_decide`.

Strong-induction bundle `IndHypFull n` (`Fintype.card W < n`, universe `Type`):
1. `P1`: `4 ≤ |W| → 2|W| - 2 ≤ e(H) → 4 ≤ (goodSet H).card`
2. `P1_indep`: `IsThreeConnected H → 5 ≤ |W| → e(H) = 2|W| - 2 → 5 ≤ |goodSet H| ∨ goodSet H` independent
3. `P2`: `IsThreeConnected H → 5 ≤ |W| → e(H) = 2|W| - 2 → deg z = 3 → 1 ≤ |goodSet H \ ({z} ∪ N(z))|`
4. `P_dense`: `5 ≤ |W| → 2|W| - 1 ≤ e(H) → 5 ≤ (goodSet H).card`
-/

@[expose] public section

open SimpleGraph

namespace Erdos916Proofs

/-- Full strong-induction hypothesis extending `IndHyp n` with `P_dense`. -/
def IndHypFull (n : ℕ) : Prop :=
  IndHyp n ∧
  (∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Fintype.card W < n → 5 ≤ Fintype.card W → 2 * Fintype.card W - 1 ≤ H.edgeFinset.card →
      5 ≤ (goodSet H).card)

/-! ### Small Combinatorial & Walk Helpers -/

lemma mem_of_eq_mem {α : Type*} {s : Finset α} {x y : α} (h : x = y) (hy : y ∈ s) : x ∈ s :=
  h.symm ▸ hy

lemma not_mem_of_eq_mem {α : Type*} {s : Finset α} {x y : α} (hx : x ∉ s) (hy : y ∈ s) : x ≠ y :=
  fun h => hx (h ▸ hy)

lemma disjoint_ne {α : Type*} {s t : Finset α} (hd : Disjoint s t) {x y : α}
    (hx : x ∈ s) (hy : y ∈ t) : x ≠ y :=
  fun h => Finset.disjoint_left.1 hd hx (h ▸ hy)

lemma card_edgesIn_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (edgesIn G ∅).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he; rw [mem_edgesIn] at he
  induction e using Sym2.ind with | _ x _ => exact Finset.notMem_empty x (he.2 x (by simp))

lemma edgesIn_singleton_empty {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : edgesIn G {v} = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he; rw [mem_edgesIn] at he
  induction e using Sym2.ind with | _ x y =>
  exact G.ne_of_adj he.1 ((Finset.mem_singleton.1 (he.2 x (by simp))).trans
    (Finset.mem_singleton.1 (he.2 y (by simp))).symm)

lemma finset_card_coe_set {V : Type*} [DecidableEq V] (S : Finset V) :
    Fintype.card (S : Set V) = S.card := by
  change Fintype.card ↥S = S.card
  exact Fintype.card_coe S

lemma card_edgesIn_le_choose2 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Z : Finset V) :
    (edgesIn G Z).card ≤ Z.card * (Z.card - 1) / 2 := by
  have h := twice_card_edgeFinset_le (G.induce (Z : Set V))
  rw [card_edgeFinset_induce_eq_card_edgesIn, finset_card_coe_set] at h
  omega

lemma card_edgesIn_univ_erase_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (z : V) :
    (G.induce ((Finset.univ.erase z : Finset V) : Set V)).edgeFinset.card + G.degree z =
      G.edgeFinset.card := by
  rw [card_edgeFinset_induce_eq_card_edgesIn, card_edgesIn_erase]

lemma card_add_three_le_of_deg_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {v : V}
    (hv : v ∈ S) (hdeg : 3 ≤ G.degree v) (hnb : ∀ w, G.Adj v w → w ∈ S) :
    4 ≤ S.card := by
  have hsub : insert v (G.neighborFinset v) ⊆ S := fun w hw => by
    rcases Finset.mem_insert.1 hw with rfl | hn
    · exact hv
    · exact hnb w ((SimpleGraph.mem_neighborFinset G v w).1 hn)
  calc 4 ≤ 1 + G.degree v := by omega
    _ = (insert v (G.neighborFinset v)).card := by
        rw [Finset.card_insert_of_notMem (by simp), SimpleGraph.card_neighborFinset_eq_degree, add_comm]
    _ ≤ S.card := Finset.card_le_card hsub

/-- Any walk inside a 2-connected set `B` connecting `x, y ∈ B`. -/
lemma path_in_B {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {B : Finset V} (hB : IsTwoConnectedSet G B) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ v ∈ p.support, v ∈ B := by
  have hrem : ((B.erase x).erase y).Nonempty := Finset.card_pos.1 (by
    have := hB.1
    by_cases hxy : x = y
    · subst hxy; rw [Finset.erase_idem, Finset.card_erase_of_mem hx]; omega
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩),
          Finset.card_erase_of_mem hx]; omega)
  rcases hrem with ⟨t, ht⟩
  have htB : t ∈ B := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht)
  have htx : t ≠ x := (Finset.mem_erase.1 (Finset.mem_of_mem_erase ht)).1
  have hty : t ≠ y := (Finset.mem_erase.1 ht).1
  obtain ⟨p, hp, hpS⟩ := (hB.2 t htB).2 x (Finset.mem_erase.2 ⟨htx.symm, hx⟩)
    y (Finset.mem_erase.2 ⟨hty.symm, hy⟩)
  exact ⟨p, hp, fun v hv => Finset.mem_of_mem_erase (hpS v hv)⟩

/-- Extract `u → a` from `p : u → w` passing through `a`, staying inside `K ∪ {u}`. -/
lemma takeUntil_a_in {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {K : Finset V} {u w a : V} (hwK : w ∉ K) (haK : a ∈ K)
    {p : G.Walk u w} (hp : p.IsPath) (ha_p : a ∈ p.support)
    (hp_in : ∀ x ∈ p.support, x = u ∨ x = w ∨ x ∈ K) :
    ∃ q : G.Walk u a, q.IsPath ∧ ∀ x ∈ q.support, x = u ∨ x ∈ K := by
  refine ⟨p.takeUntil a ha_p, hp.takeUntil ha_p, fun x hx => ?_⟩
  rcases hp_in x (Walk.support_takeUntil_subset_support p ha_p hx) with h | h | h
  · exact Or.inl h
  · exfalso
    have hsp : p.support = (p.takeUntil a ha_p).support ++ (p.dropUntil a ha_p).support.tail := by
      have hts := congrArg Walk.support (Walk.take_spec p ha_p)
      rw [Walk.support_append] at hts; exact hts.symm
    have hwt : w ∈ (p.dropUntil a ha_p).support.tail := by
      by_cases haw : a = w
      · exact (hwK (haw ▸ haK)).elim
      · cases hc : p.dropUntil a ha_p with
        | nil => exact (haw rfl).elim
        | cons _ rest => simp only [Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support rest
    exact (List.nodup_append.1 (hsp ▸ hp.support_nodup)).2.2 w (h ▸ hx) w hwt rfl
  · exact Or.inr h

/-- Extract `w → a` from `p : u → w` passing through `a`, staying inside `K ∪ {w}`. -/
lemma dropUntil_a_rev_in {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {K : Finset V} {u w a : V} (huK : u ∉ K) (haK : a ∈ K)
    {p : G.Walk u w} (hp : p.IsPath) (ha_p : a ∈ p.support)
    (hp_in : ∀ x ∈ p.support, x = u ∨ x = w ∨ x ∈ K) :
    ∃ q : G.Walk w a, q.IsPath ∧ ∀ x ∈ q.support, x = w ∨ x ∈ K :=
  takeUntil_a_in huK haK hp.reverse (by simpa [Walk.support_reverse] using ha_p)
    (fun x hx => by rcases hp_in x (by simpa [Walk.support_reverse] using hx) with h | h | h <;> tauto)

/-- In a path `p : u → a`, its length is `≥ 2` whenever `z ∈ p.support` and `z ≠ u, z ≠ a`. -/
lemma two_le_length_of_mem_interior {V : Type*} {G : SimpleGraph V} {u a z : V}
    (p : G.Walk u a) (hz : z ∈ p.support) (hzu : z ≠ u) (hza : z ≠ a) : 2 ≤ p.length := by
  cases p with
  | nil => simp at hz; exact (hzu hz).elim
  | cons _ rest =>
    cases rest with
    | nil => simp at hz; exact (hz.elim hzu hza).elim
    | cons _ _ => simp

/-- Build a good vertex `a` from a cycle `r₁.append r₂` avoiding `a` and containing `{u, w, z}`. -/
lemma isGoodVertex_m1_of_two_paths {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u w a z : V}
    (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z) (hua : G.Adj a u) (hwa : G.Adj a w) (haz : G.Adj a z)
    (r₁ : G.Walk u w) (r₂ : G.Walk w u) (hr₁ : r₁.IsPath) (hr₂ : r₂.IsPath)
    (hlen : 3 ≤ r₁.length + r₂.length)
    (hinter : ∀ x ∈ r₁.support, x ∈ r₂.support → x = u ∨ x = w)
    (ha₁ : a ∉ r₁.support) (ha₂ : a ∉ r₂.support) (hz₁ : z ∈ r₁.support) :
    IsGoodVertex G a := by
  have hc := isCycle_append_of_inter hr₁ hr₂ huw hlen hinter
  refine isGoodVertex_of_three_subset hc ?_ huw huz hwz ?_ ?_ ?_
  · rw [mem_support_append_iff]; rintro (h | h) <;> contradiction
  · exact ⟨(mem_support_append_iff _ _ u).2 (Or.inl (Walk.start_mem_support r₁)), hua⟩
  · exact ⟨(mem_support_append_iff _ _ w).2 (Or.inl (Walk.end_mem_support r₁)), hwa⟩
  · exact ⟨(mem_support_append_iff _ _ z).2 (Or.inl hz₁), haz⟩

/-- Every disconnected graph on `S` (`4 ≤ |S|`) with `e(S) ≥ 2|S| - 3` has a proper subset `Z`
(`4 ≤ |Z| < |S|`) with `e(Z) ≥ 2|Z| - 2`. -/
lemma dense_piece_of_disconnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}
    (hS4 : 4 ≤ S.card) (he : 2 * S.card - 3 ≤ (edgesIn G S).card)
    (hnotc : ¬ IsConnectedSet (G.induce (S : Set V))
      ((Finset.univ : Finset (S : Set V)) : Set (S : Set V))) :
    ∃ Z : Finset V, Z ⊆ S ∧ 4 ≤ Z.card ∧ Z.card < S.card ∧
      2 * Z.card - 2 ≤ (edgesIn G Z).card := by
  let GS := G.induce (S : Set V)
  have hS_ft : Fintype.card (S : Set V) = S.card := finset_card_coe_set S
  have hSne : (Finset.univ : Finset (S : Set V)).Nonempty :=
    Finset.card_pos.1 (by rw [Finset.card_univ, hS_ft]; omega)
  obtain ⟨A, B, hAne, hBne, hAB, hun, hno⟩ := partition_of_not_isConnectedSet GS Finset.univ hSne hnotc
  have hcov : ∀ x y, GS.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := fun x y hxy => by
    rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ x) with hx1 | hx2 <;>
    rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ y) with hy1 | hy2
    · exact Or.inl ⟨hx1, hy1⟩
    · exact (hno x hx1 y hy2 hxy).elim
    · exact (hno y hy1 x hx2 hxy.symm).elim
    · exact Or.inr ⟨hx2, hy2⟩
  have hsum_e := card_edgesIn_union_eq GS A B hcov
  rw [hun, edgesIn_univ, Finset.disjoint_iff_inter_eq_empty.1 hAB, card_edgesIn_empty,
      card_edgeFinset_induce_eq_card_edgesIn] at hsum_e
  have hsum_c : A.card + B.card = S.card := by
    have := Finset.card_union_of_disjoint hAB
    rw [hun, Finset.card_univ, hS_ft] at this; exact this.symm
  have hAp : 1 ≤ A.card := Finset.card_pos.2 hAne
  have hBp : 1 ≤ B.card := Finset.card_pos.2 hBne
  have hlift : ∀ Z : Finset (S : Set V), 4 ≤ Z.card → Z.card < S.card →
      2 * Z.card - 2 ≤ (edgesIn GS Z).card →
      ∃ Z' : Finset V, Z' ⊆ S ∧ 4 ≤ Z'.card ∧ Z'.card < S.card ∧
        2 * Z'.card - 2 ≤ (edgesIn G Z').card := fun Z hZ4 hZlt hZe => by
    let Z' : Finset V := Z.image Subtype.val
    have hZ'c : Z'.card = Z.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hZ'sub : Z' ⊆ S := fun v hv => by
      rcases Finset.mem_image.1 hv with ⟨x, _, rfl⟩; exact x.property
    have hZ'e : (edgesIn G Z').card = (edgesIn GS Z).card := by
      refine (Finset.card_bij (fun e _ => e.map Subtype.val) ?_
        (fun _ _ _ _ h => Sym2.map.injective Subtype.val_injective h) ?_).symm
      · intro e he'; rw [mem_edgesIn] at he' ⊢
        induction e using Sym2.ind with | _ x y =>
        refine ⟨he'.1, fun z hz => ?_⟩
        change z ∈ s(x.val, y.val) at hz; rw [Sym2.mem_iff] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_image_of_mem _ (he'.2 _ (by simp))
      · intro e he'; rw [mem_edgesIn] at he'
        induction e using Sym2.ind with | _ x y =>
        rcases Finset.mem_image.1 (he'.2 x (by simp)) with ⟨x', hx', rfl⟩
        rcases Finset.mem_image.1 (he'.2 y (by simp)) with ⟨y', hy', rfl⟩
        refine ⟨s(x', y'), (mem_edgesIn _ _ _).2 ⟨he'.1, fun z hz => by
          simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩, by simp⟩
    exact ⟨Z', hZ'sub, by omega, by omega, by omega⟩
  by_cases hAe : 4 ≤ A.card ∧ 2 * A.card - 2 ≤ (edgesIn GS A).card
  · exact hlift A hAe.1 (by omega) hAe.2
  · have hAle : (edgesIn GS A).card ≤ if A.card = 1 then 0 else 2 * A.card - 3 := by
      split_ifs with h1
      · have := card_edgesIn_le_choose2 GS A; rw [h1] at this; omega
      · by_cases h4 : 4 ≤ A.card
        · omega
        · have hb := card_edgesIn_le_choose2 GS A
          have hc : A.card = 2 ∨ A.card = 3 := by omega
          rcases hc with hc | hc <;> rw [hc] at hb ⊢ <;> omega
    have hBe : 2 * B.card - 2 ≤ (edgesIn GS B).card := by
      split_ifs at hAle with h1 <;> omega
    have hB4 : 4 ≤ B.card := by
      by_contra hlt4
      have hb := card_edgesIn_le_choose2 GS B
      have hc : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 := by omega
      rcases hc with hc | hc | hc
      · rw [hc] at hb
        have hA4 : 4 ≤ A.card := by
          by_contra hltA
          have hbA := card_edgesIn_le_choose2 GS A
          have hA3 : A.card = 3 := by omega
          rw [hA3] at hbA; omega
        exact hAe ⟨hA4, by omega⟩
      · rw [hc] at hb hBe; omega
      · rw [hc] at hb hBe; omega
    exact hlift B hB4 (by omega) hBe

/-- In a 2-connected graph, for any 2-cut `{p, q}` separating `A, B`, `p` and `q` are joined by
a simple path inside `A ∪ {p, q}`. -/
lemma hasPathIn_side_of_isTwoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h2 : IsTwoConnected G) {p q : V} {A B : Finset V}
    (hpq : p ≠ q) (hAne : A.Nonempty) (_hBne : B.Nonempty) (_hAB : Disjoint A B)
    (hpA : p ∉ A) (hqA : q ∉ A) (hpB : p ∉ B) (hqB : q ∉ B)
    (hun : A ∪ B = (Finset.univ.erase p).erase q)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    HasPathIn G ((A ∪ {p, q} : Finset V) : Set V) p q := by
  rcases hAne with ⟨a0, ha0⟩
  obtain ⟨r₁, hr₁_p, hr₁_S⟩ : ∃ r₁ : G.Walk p a0, r₁.IsPath ∧ ∀ x ∈ r₁.support, x = p ∨ x ∈ A := by
    obtain ⟨pw, _, hpw⟩ := (h2.2 q).2 a0 (Set.mem_compl_singleton_iff.2 fun h => hqA (h ▸ ha0))
      p (Set.mem_compl_singleton_iff.2 hpq)
    obtain ⟨y, hy, r, hrp, hrsub, hrfirst⟩ := first_hit_in_set pw (Aᶜ : Set V) (show p ∉ A from hpA)
    have hyp : y = p := by
      by_contra hne
      cases hrev : r.reverse with
      | nil => exact (hy ha0).elim
      | @cons _ s _ hys _ =>
        have hs_r : s ∈ r.support := by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
        have hsA : s ∈ A := by by_contra hns; exact G.ne_of_adj hys (hrfirst s hs_r hns).symm
        have hyq : y ≠ q := Set.mem_compl_singleton_iff.1 (hpw y (hrsub y (Walk.end_mem_support r)))
        have hyB : y ∈ B := (Finset.mem_union.1
          (hun ▸ Finset.mem_erase.2 ⟨hyq, Finset.mem_erase.2 ⟨hne, Finset.mem_univ y⟩⟩)).resolve_left hy
        exact hno s hsA y hyB hys.symm
    exact ⟨(r.copy rfl hyp).reverse, by simpa using hrp.reverse, fun x hx => by
      have hxr : x ∈ r.support := by simpa [Walk.support_reverse] using hx
      by_cases hxA : x ∈ A
      · exact Or.inr hxA
      · exact Or.inl ((hrfirst x hxr hxA).trans hyp)⟩
  obtain ⟨r₂, hr₂_p, hr₂_S⟩ : ∃ r₂ : G.Walk a0 q, r₂.IsPath ∧ ∀ x ∈ r₂.support, x = q ∨ x ∈ A := by
    obtain ⟨pw, _, hpw⟩ := (h2.2 p).2 a0 (Set.mem_compl_singleton_iff.2 fun h => hpA (h ▸ ha0))
      q (Set.mem_compl_singleton_iff.2 hpq.symm)
    obtain ⟨y, hy, r, hrp, hrsub, hrfirst⟩ := first_hit_in_set pw (Aᶜ : Set V) (show q ∉ A from hqA)
    have hyq : y = q := by
      by_contra hne
      cases hrev : r.reverse with
      | nil => exact (hy ha0).elim
      | @cons _ s _ hys _ =>
        have hs_r : s ∈ r.support := by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
        have hsA : s ∈ A := by by_contra hns; exact G.ne_of_adj hys (hrfirst s hs_r hns).symm
        have hyp : y ≠ p := Set.mem_compl_singleton_iff.1 (hpw y (hrsub y (Walk.end_mem_support r)))
        have hyB : y ∈ B := (Finset.mem_union.1
          (hun ▸ Finset.mem_erase.2 ⟨hne, Finset.mem_erase.2 ⟨hyp, Finset.mem_univ y⟩⟩)).resolve_left hy
        exact hno s hsA y hyB hys.symm
    exact ⟨r.copy rfl hyq, by simpa using hrp, fun x hx => by
      have hxr : x ∈ r.support := by simpa using hx
      by_cases hxA : x ∈ A
      · exact Or.inr hxA
      · exact Or.inl ((hrfirst x hxr hxA).trans hyq)⟩
  exact HasPathIn.of_walk (r₁.append r₂) fun x hx => by
    rcases (mem_support_append_iff r₁ r₂ x).1 hx with h1 | h2'
    · rcases hr₁_S x h1 with rfl | hA <;> [exact Finset.mem_union_right _ (by simp); exact Finset.mem_union_left _ hA]
    · rcases hr₂_S x h2' with rfl | hA <;> [exact Finset.mem_union_right _ (by simp); exact Finset.mem_union_left _ hA]

/-- In a non-3-connected graph on `n ≥ 5` vertices:
* `e = 2n - 2 → 4 ≤ (goodSet G).card`
* `e = 2n - 1 → 5 ≤ (goodSet G).card` -/
lemma good_of_not_three_conn {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (hlt : Fintype.card V ≤ n) (hn : 5 ≤ Fintype.card V)
    (hnot3 : ¬ IsThreeConnected G)
    {k : ℕ} (hk : k = 4 ∨ k = 5)
    (he : G.edgeFinset.card = 2 * Fintype.card V - (if k = 4 then 2 else 1)) :
    k ≤ (goodSet G).card := by
  have hk_bound : ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < n → (if k = 4 then 4 else 5) ≤ Fintype.card W →
      2 * Fintype.card W - (if k = 4 then 2 else 1) ≤ H.edgeFinset.card →
      k ≤ (goodSet H).card := by
    intro W _ _ H _ hWlt hW4 hWe
    rcases hk with rfl | rfl
    · exact ih.1.1 W H hWlt (by simpa using hW4) (by simpa using hWe)
    · exact ih.2 W H hWlt (by simpa using hW4) (by simpa using hWe)
  -- Case 1: minimum degree ≤ 2 → delete `v`.
  by_cases hdeg2 : ∃ v : V, G.degree v ≤ 2
  · rcases hdeg2 with ⟨v, hv⟩
    let S : Finset V := Finset.univ.erase v
    have hSc : S.card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hS_ft : Fintype.card (S : Set V) = S.card := finset_card_coe_set S
    have hSe : (G.induce (S : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card :=
      card_edgesIn_univ_erase_eq G v
    rcases hk with rfl | rfl
    · have h4 := ih.1.1 (S : Set V) (G.induce (S : Set V))
        (by rw [hS_ft]; omega) (by rw [hS_ft]; omega) (by rw [hS_ft]; simp at he; omega)
      exact h4.trans (card_goodSet_induce_le_inter.trans (Finset.card_le_card Finset.inter_subset_left))
    · by_cases hn5 : Fintype.card V = 5
      · have := twice_card_edgeFinset_le (G.induce (S : Set V))
        rw [hS_ft, hSc, hn5] at this; simp at he; omega
      · have h5 := ih.2 (S : Set V) (G.induce (S : Set V))
          (by rw [hS_ft]; omega) (by rw [hS_ft]; omega) (by rw [hS_ft]; simp at he; omega)
        exact h5.trans (card_goodSet_induce_le_inter.trans (Finset.card_le_card Finset.inter_subset_left))
  push Not at hdeg2
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := fun v => hdeg2 v
  have hside_k : ∀ Z : Finset V, 4 ≤ Z.card → Z.card < Fintype.card V →
      2 * Z.card - (if k = 4 then 2 else 1) ≤ (edgesIn G Z).card → k ≤ (goodSet G).card :=
    fun Z hZ4 hZlt hZe => by
      have hZ_ft : Fintype.card (Z : Set V) = Z.card := finset_card_coe_set Z
      have hZ5 : (if k = 4 then 4 else 5) ≤ Z.card := by
        rcases hk with rfl | rfl
        · simpa using hZ4
        · simp at hZe ⊢
          by_contra hlt5; have hb := card_edgesIn_le_choose2 G Z
          have hc : Z.card = 4 := by omega
          rw [hc] at hb hZe; omega
      have hg := hk_bound (Z : Set V) (G.induce (Z : Set V))
        (by rw [hZ_ft]; omega) (by rw [hZ_ft]; exact hZ5)
        (by rw [card_edgeFinset_induce_eq_card_edgesIn, hZ_ft]; exact hZe)
      exact hg.trans (card_goodSet_induce_le_inter.trans (Finset.card_le_card Finset.inter_subset_left))
  rcases exists_cut_of_not_isThreeConnected G (by omega) hnot3 with h0 | h1 | h2
  · rcases h0 with ⟨A, B, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, hun, hno⟩
    have hcov : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := fun x y hxy => by
      rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ x) with hx1 | hx2 <;>
      rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ y) with hy1 | hy2
      · exact Or.inl ⟨hx1, hy1⟩
      · exact (hno x hx1 y hy2 hxy).elim
      · exact (hno y hy1 x hx2 hxy.symm).elim
      · exact Or.inr ⟨hx2, hy2⟩
    have hse := card_edgesIn_union_eq G A B hcov
    rw [hun, edgesIn_univ, Finset.disjoint_iff_inter_eq_empty.1 hAB, card_edgesIn_empty] at hse
    have hsc : A.card + B.card = Fintype.card V := by
      have := Finset.card_union_of_disjoint hAB; rw [hun, Finset.card_univ] at this; exact this.symm
    have hA4 : 4 ≤ A.card := card_add_three_le_of_deg_ge ha0 (hdeg3 a0) fun w hw =>
      (Finset.mem_union.1 (hun ▸ Finset.mem_univ w)).resolve_right fun hB => hno a0 ha0 w hB hw
    have hB4 : 4 ≤ B.card := card_add_three_le_of_deg_ge hb0 (hdeg3 b0) fun w hw =>
      (Finset.mem_union.1 (hun ▸ Finset.mem_univ w)).resolve_left fun hA => hno w hA b0 hb0 hw.symm
    by_cases hA_d : 2 * A.card - (if k = 4 then 2 else 1) ≤ (edgesIn G A).card
    · exact hside_k A hA4 (by omega) hA_d
    · exact hside_k B hB4 (by omega) (by rcases hk with rfl | rfl <;> simp at he hA_d ⊢ <;> omega)
  · rcases h1 with ⟨v, A, B, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, _, _, hun, hno⟩
    let X : Finset V := insert v A; let Y : Finset V := insert v B
    have hXY_un : X ∪ Y = Finset.univ := by
      ext w; simp only [X, Y, Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
      by_cases hwv : w = v; · exact Or.inl (Or.inl hwv)
      rcases Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hwv, Finset.mem_univ w⟩) with hA | hB
      · exact Or.inl (Or.inr hA)
      · exact Or.inr (Or.inr hB)
    have hXY_int : X ∩ Y = {v} := by
      ext w; simp only [X, Y, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => by
        rcases h1 with rfl | hA; · rfl
        rcases h2 with rfl | hB; · rfl
        exact (Finset.disjoint_left.1 hAB hA hB).elim,
        fun hw => ⟨Or.inl hw, Or.inl hw⟩⟩
    have hsc : X.card + Y.card = Fintype.card V + 1 := by
      have := Finset.card_union_add_card_inter X Y
      rw [hXY_un, Finset.card_univ, hXY_int, Finset.card_singleton] at this; omega
    have hcov : ∀ x y, G.Adj x y → (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) := fun x y hxy => by
      by_cases hxv : x = v
      · by_cases hyv : y = v
        · exact Or.inl ⟨Finset.mem_insert.2 (Or.inl hxv), Finset.mem_insert.2 (Or.inl hyv)⟩
        · rcases Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩) with hA | hB
          · exact Or.inl ⟨Finset.mem_insert.2 (Or.inl hxv), Finset.mem_insert_of_mem hA⟩
          · exact Or.inr ⟨Finset.mem_insert.2 (Or.inl hxv), Finset.mem_insert_of_mem hB⟩
      · rcases Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hxv, Finset.mem_univ x⟩) with hA | hB
        · refine Or.inl ⟨Finset.mem_insert_of_mem hA, ?_⟩
          by_cases hyv : y = v; · exact Finset.mem_insert.2 (Or.inl hyv)
          exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩)).resolve_right
            fun hB => hno x hA y hB hxy)
        · refine Or.inr ⟨Finset.mem_insert_of_mem hB, ?_⟩
          by_cases hyv : y = v; · exact Finset.mem_insert.2 (Or.inl hyv)
          exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩)).resolve_left
            fun hA => hno y hA x hB hxy.symm)
    have hse := card_edgesIn_union_eq G X Y hcov
    rw [hXY_un, edgesIn_univ, hXY_int, card_edgesIn_singleton] at hse
    have hX4 : 4 ≤ X.card := card_add_three_le_of_deg_ge (Finset.mem_insert_of_mem ha0) (hdeg3 a0) fun w hw => by
      by_cases hwv : w = v; · exact Finset.mem_insert.2 (Or.inl hwv)
      exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hwv, Finset.mem_univ w⟩)).resolve_right
        fun hB => hno a0 ha0 w hB hw)
    have hY4 : 4 ≤ Y.card := card_add_three_le_of_deg_ge (Finset.mem_insert_of_mem hb0) (hdeg3 b0) fun w hw => by
      by_cases hwv : w = v; · exact Finset.mem_insert.2 (Or.inl hwv)
      exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hwv, Finset.mem_univ w⟩)).resolve_left
        fun hA => hno w hA b0 hb0 hw.symm)
    by_cases hX_d : 2 * X.card - (if k = 4 then 2 else 1) ≤ (edgesIn G X).card
    · exact hside_k X hX4 (by omega) hX_d
    · exact hside_k Y hY4 (by omega) (by rcases hk with rfl | rfl <;> simp at he hX_d ⊢ <;> omega)
  · -- 2-cut `{p, q}`: if `¬ IsTwoConnected G`, handle 0-/1-cut directly; else both sides connect `p` to `q`!
    by_cases h2conn : IsTwoConnected G
    · rcases h2 with ⟨p, q, A, B, hpq, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, hpA, hqA, hpB, hqB, hun, hno⟩
      let X : Finset V := A ∪ {p, q}; let Y : Finset V := B ∪ {p, q}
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
      have hcov : ∀ x y, G.Adj x y → (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) := fun x y hxy => by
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
        rcases Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ x⟩⟩) with hA | hB
        · refine Or.inl ⟨Finset.mem_union_left _ hA, ?_⟩
          by_cases hy1 : y = p; · exact Finset.mem_union_right _ (by simp [hy1])
          by_cases hy2 : y = q; · exact Finset.mem_union_right _ (by simp [hy2])
          exact Finset.mem_union_left _ ((Finset.mem_union.1
            (hun ▸ Finset.mem_erase.2 ⟨hy2, Finset.mem_erase.2 ⟨hy1, Finset.mem_univ y⟩⟩)).resolve_right
            fun hB => hno x hA y hB hxy)
        · refine Or.inr ⟨Finset.mem_union_left _ hB, ?_⟩
          by_cases hy1 : y = p; · exact Finset.mem_union_right _ (by simp [hy1])
          by_cases hy2 : y = q; · exact Finset.mem_union_right _ (by simp [hy2])
          exact Finset.mem_union_left _ ((Finset.mem_union.1
            (hun ▸ Finset.mem_erase.2 ⟨hy2, Finset.mem_erase.2 ⟨hy1, Finset.mem_univ y⟩⟩)).resolve_left
            fun hA => hno y hA x hB hxy.symm)
      have hse := card_edgesIn_union_eq G X Y hcov
      rw [hXY_un, edgesIn_univ, hXY_int, card_edgesIn_pair G hpq] at hse
      have hX4 : 4 ≤ X.card := card_add_three_le_of_deg_ge (Finset.mem_union_left _ ha0) (hdeg3 a0) fun w hw => by
        by_cases h1 : w = p; · exact Finset.mem_union_right _ (by simp [h1])
        by_cases h2 : w = q; · exact Finset.mem_union_right _ (by simp [h2])
        exact Finset.mem_union_left _ ((Finset.mem_union.1
          (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ w⟩⟩)).resolve_right
          fun hB => hno a0 ha0 w hB hw)
      have hY4 : 4 ≤ Y.card := card_add_three_le_of_deg_ge (Finset.mem_union_left _ hb0) (hdeg3 b0) fun w hw => by
        by_cases h1 : w = p; · exact Finset.mem_union_right _ (by simp [h1])
        by_cases h2 : w = q; · exact Finset.mem_union_right _ (by simp [h2])
        exact Finset.mem_union_left _ ((Finset.mem_union.1
          (hun ▸ Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, Finset.mem_univ w⟩⟩)).resolve_left
          fun hA => hno w hA b0 hb0 hw.symm)
      have hpqX : HasPathIn G (X : Set V) p q :=
        hasPathIn_side_of_isTwoConnected h2conn hpq ⟨a0, ha0⟩ ⟨b0, hb0⟩ hAB hpA hqA hpB hqB hun hno
      have hpqY : HasPathIn G (Y : Set V) p q :=
        hasPathIn_side_of_isTwoConnected h2conn hpq ⟨b0, hb0⟩ ⟨a0, ha0⟩ hAB.symm hpB hqB hpA hqA
          (by rw [Finset.union_comm]; exact hun) (fun x hx y hy hxy => hno y hy x hx hxy.symm)
      have hside4 : ∀ Z : Finset V, 4 ≤ Z.card → Z.card < Fintype.card V →
          2 * Z.card - 2 ≤ (edgesIn G Z).card → 4 ≤ (goodSet G ∩ Z).card := fun Z hZ4 hZlt hZe => by
        have hZ_ft : Fintype.card (Z : Set V) = Z.card := finset_card_coe_set Z
        exact (ih.1.1 (Z : Set V) (G.induce (Z : Set V))
          (by rw [hZ_ft]; omega) (by rw [hZ_ft]; exact hZ4)
          (by rw [card_edgeFinset_induce_eq_card_edgesIn, hZ_ft]; exact hZe)).trans
          card_goodSet_induce_le_inter
      have htwo_in : ∀ (Z O : Finset V), Z ∩ O = {p, q} →
          4 ≤ Z.card → Z.card < Fintype.card V → ¬ G.Adj p q →
          (edgesIn G Z).card = 2 * Z.card - 3 → HasPathIn G (O : Set V) p q →
          2 ≤ (goodSet G ∩ (Z \ {p, q})).card := fun Z O hZO hZ4 hZlt hnpq hZe hpath => by
        classical
        have hpZ : p ∈ Z := (Finset.mem_inter.1 (by rw [hZO]; simp)).1
        have hqZ : q ∈ Z := (Finset.mem_inter.1 (by rw [hZO]; simp)).1
        let pZ : Z := ⟨p, hpZ⟩; let qZ : Z := ⟨q, hqZ⟩
        let GZ := G.induce (Z : Set V); let Z' := addEdge GZ pZ qZ
        have hZ_ft : Fintype.card (Z : Set V) = Z.card := finset_card_coe_set Z
        have hZ'e : 2 * Z.card - 2 ≤ Z'.edgeFinset.card := by
          have hadd := card_edgeSet_ncard_addEdge GZ (a := pZ) (b := qZ)
            (fun h => hpq (congrArg Subtype.val h)) hnpq
          have heq : Z'.edgeFinset.card = (edgesIn G Z).card + 1 := by
            rw [← ncard_edgeSet_eq_card_edgeFinset]
            change (addEdge GZ pZ qZ).edgeSet.ncard = (edgesIn G Z).card + 1
            rw [hadd, ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_induce_eq_card_edgesIn]
          omega
        have h4Z := ih.1.1 (Z : Set V) Z' (by rw [hZ_ft]; omega) (by rw [hZ_ft]; exact hZ4)
          (by rw [hZ_ft]; exact hZ'e)
        have h2Z : 2 ≤ (goodSet Z' \ {pZ, qZ}).card := by
          have hsd := Finset.card_sdiff_add_card_inter (goodSet Z') ({pZ, qZ} : Finset Z)
          have hle : (goodSet Z' ∩ {pZ, qZ}).card ≤ 2 :=
            (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
          omega
        obtain ⟨r, hrp, hrO⟩ := hpath
        let embZ : Z ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub : (goodSet Z' \ {pZ, qZ}).image embZ ⊆ goodSet G ∩ (Z \ {p, q}) := by
          intro x hx; rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩
          rcases Finset.mem_sdiff.1 hv with ⟨hvg, hvn⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvn
          have hgv : IsGoodVertex G v.val :=
            isGoodVertex_replace_edge embZ (a := pZ) (b := qZ) (v := v)
              (fun x₁ x₂ hxy hne => by
                rcases addEdge_adj.1 hxy with h0 | ⟨hp', _⟩
                · exact h0
                · exfalso; apply hne; rw [Sym2.eq_iff]; exact hp')
              (fun h => hpq (congrArg Subtype.val h)) ((mem_goodSet Z' v).1 hvg) hvn.1 hvn.2
              r hrp (fun z hz y hy => by
                have hmem : y.val ∈ Z ∩ O := Finset.mem_inter.2 ⟨y.property, (show z = y.val from hy) ▸ hrO z hz⟩
                rw [hZO] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                exact hmem.elim (fun e => Or.inl (Subtype.ext e)) (fun e => Or.inr (Subtype.ext e)))
          refine Finset.mem_inter.2 ⟨(mem_goodSet G v.val).2 hgv, Finset.mem_sdiff.2 ⟨v.property, ?_⟩⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => hvn.1 (Subtype.ext e), fun e => hvn.2 (Subtype.ext e)⟩
        calc 2 ≤ (goodSet Z' \ {pZ, qZ}).card := h2Z
          _ = ((goodSet Z' \ {pZ, qZ}).image embZ).card := (Finset.card_image_of_injective _ embZ.injective).symm
          _ ≤ (goodSet G ∩ (Z \ {p, q})).card := Finset.card_le_card hsub
      rcases hk with rfl | rfl
      · simp at he
        by_cases hX_d : 2 * X.card - 2 ≤ (edgesIn G X).card
        · exact (hside4 X hX4 (by omega) hX_d).trans (Finset.card_le_card Finset.inter_subset_left)
        by_cases hY_d : 2 * Y.card - 2 ≤ (edgesIn G Y).card
        · exact (hside4 Y hY4 (by omega) hY_d).trans (Finset.card_le_card Finset.inter_subset_left)
        have hnpq : ¬ G.Adj p q := fun h => by simp [h] at he hse; omega
        have hXe : (edgesIn G X).card = 2 * X.card - 3 := by simp [hnpq] at hse; omega
        have hYe : (edgesIn G Y).card = 2 * Y.card - 3 := by simp [hnpq] at hse; omega
        have h2X := htwo_in X Y hXY_int hX4 (by omega) hnpq hXe hpqY
        have h2Y := htwo_in Y X (by rw [Finset.inter_comm]; exact hXY_int) hY4 (by omega) hnpq hYe hpqX
        have hdisj : Disjoint (goodSet G ∩ (X \ {p, q})) (goodSet G ∩ (Y \ {p, q})) :=
          Finset.disjoint_left.2 fun x hx1 hx2 => by
            have h1 := Finset.mem_sdiff.1 (Finset.mem_inter.1 hx1).2
            have h2 := Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).2
            have hm : x ∈ X ∩ Y := Finset.mem_inter.2 ⟨h1.1, h2.1⟩
            rw [hXY_int] at hm; exact h1.2 hm
        calc 4 ≤ (goodSet G ∩ (X \ {p, q})).card + (goodSet G ∩ (Y \ {p, q})).card := by omega
          _ = ((goodSet G ∩ (X \ {p, q})) ∪ (goodSet G ∩ (Y \ {p, q}))).card :=
              (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ (goodSet G).card := Finset.card_le_card (Finset.union_subset
              Finset.inter_subset_left Finset.inter_subset_left)
      · simp at he
        by_cases hX_5 : 2 * X.card - 1 ≤ (edgesIn G X).card
        · exact hside_k X hX4 (by omega) (by simpa using hX_5)
        by_cases hY_5 : 2 * Y.card - 1 ≤ (edgesIn G Y).card
        · exact hside_k Y hY4 (by omega) (by simpa using hY_5)
        by_cases hboth : 2 * X.card - 2 ≤ (edgesIn G X).card ∧ 2 * Y.card - 2 ≤ (edgesIn G Y).card
        · have h4X := hside4 X hX4 (by omega) hboth.1
          have h4Y := hside4 Y hY4 (by omega) hboth.2
          have hsub_int : (goodSet G ∩ X) ∩ (goodSet G ∩ Y) ⊆ {p, q} := fun x hx => by
            have := Finset.mem_inter.2 ⟨(Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2,
              (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2⟩
            rwa [hXY_int] at this
          have hle2 : ((goodSet G ∩ X) ∩ (goodSet G ∩ Y)).card ≤ 2 :=
            (Finset.card_le_card hsub_int).trans Finset.card_le_two
          have hun_c := Finset.card_union_add_card_inter (goodSet G ∩ X) (goodSet G ∩ Y)
          have hle_g : ((goodSet G ∩ X) ∪ (goodSet G ∩ Y)).card ≤ (goodSet G).card :=
            Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
          omega
        have hnpq : ¬ G.Adj p q := fun h => by simp [h] at hse; omega
        have hwin : ∀ (Z O : Finset V), Z ∩ O = {p, q} →
            4 ≤ Z.card → Z.card < Fintype.card V → 4 ≤ O.card → O.card < Fintype.card V →
            2 * Z.card - 2 ≤ (edgesIn G Z).card → (edgesIn G O).card = 2 * O.card - 3 →
            HasPathIn G (Z : Set V) p q → 5 ≤ (goodSet G).card :=
          fun Z O hZO hZ4 hZlt hO4 hOlt hZe hOe hpath => by
            have h4Z := hside4 Z hZ4 hZlt hZe
            have h2O := htwo_in O Z (by rw [Finset.inter_comm]; exact hZO) hO4 hOlt hnpq hOe hpath
            have hdisj : Disjoint (goodSet G ∩ Z) (goodSet G ∩ (O \ {p, q})) :=
              Finset.disjoint_left.2 fun x hx1 hx2 => by
                have h1 := (Finset.mem_inter.1 hx1).2
                have h2 := Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).2
                have hm : x ∈ Z ∩ O := Finset.mem_inter.2 ⟨h1, h2.1⟩
                rw [hZO] at hm; exact h2.2 hm
            calc 5 ≤ (goodSet G ∩ Z).card + (goodSet G ∩ (O \ {p, q})).card := by omega
              _ = ((goodSet G ∩ Z) ∪ (goodSet G ∩ (O \ {p, q}))).card :=
                  (Finset.card_union_of_disjoint hdisj).symm
              _ ≤ (goodSet G).card := Finset.card_le_card (Finset.union_subset
                  Finset.inter_subset_left Finset.inter_subset_left)
        simp [hnpq] at hse
        by_cases hXd : 2 * X.card - 2 ≤ (edgesIn G X).card
        · exact hwin X Y hXY_int hX4 (by omega) hY4 (by omega) hXd (by omega) hpqX
        · exact hwin Y X (by rw [Finset.inter_comm]; exact hXY_int) hY4 (by omega) hX4 (by omega) (by omega) (by omega) hpqY
    · -- `¬ IsTwoConnected G`: `dense_piece_of_not_isTwoConnected` gives `X` with `e(X) ≥ 2|X| - 2`
      -- (for `k = 4` immediate; for `k = 5`, split along the 0-/1-cut directly!).
      rcases hk with rfl | rfl
      · simp at he
        obtain ⟨X, hX4, hXlt, hXe⟩ := dense_piece_of_not_isTwoConnected (by omega) (by omega) h2conn
        exact hside_k X hX4 hXlt (by simpa using hXe)
      · simp at he
        have hnot_u : ¬ IsTwoConnectedSet G Finset.univ := fun h =>
          h2conn ((isTwoConnected_iff_isTwoConnectedSet_univ G).2 h)
        by_cases hconn : IsConnectedSet G ((Finset.univ : Finset V) : Set V)
        · obtain ⟨v, hv⟩ : ∃ v : V, ¬ IsConnectedSet G ((Finset.univ.erase v : Finset V) : Set V) := by
            by_contra hall; push Not at hall
            exact hnot_u ⟨by simp; omega, fun v _ => hall v⟩
          have hne : (Finset.univ.erase v).Nonempty := Finset.card_pos.1 (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega)
          obtain ⟨A, B, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, hun, hno⟩ := partition_of_not_isConnectedSet G (Finset.univ.erase v) hne hv
          let X : Finset V := insert v A; let Y : Finset V := insert v B
          have hXY_un : X ∪ Y = Finset.univ := by
            ext w; simp only [X, Y, Finset.mem_union, Finset.mem_insert, Finset.mem_univ, iff_true]
            by_cases hwv : w = v; · exact Or.inl (Or.inl hwv)
            rcases Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hwv, Finset.mem_univ w⟩) with hA | hB
            · exact Or.inl (Or.inr hA)
            · exact Or.inr (Or.inr hB)
          have hXY_int : X ∩ Y = {v} := by
            ext w; simp only [X, Y, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => by
              rcases h1 with rfl | hA; · rfl
              rcases h2 with rfl | hB; · rfl
              exact (Finset.disjoint_left.1 hAB hA hB).elim,
              fun hw => ⟨Or.inl hw, Or.inl hw⟩⟩
          have hsc : X.card + Y.card = Fintype.card V + 1 := by
            have := Finset.card_union_add_card_inter X Y
            rw [hXY_un, Finset.card_univ, hXY_int, Finset.card_singleton] at this; omega
          have hcov : ∀ x y, G.Adj x y → (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) := fun x y hxy => by
            by_cases hxv : x = v
            · by_cases hyv : y = v
              · exact Or.inl ⟨Finset.mem_insert.2 (Or.inl hxv), Finset.mem_insert.2 (Or.inl hyv)⟩
              · rcases Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩) with hA | hB
                · exact Or.inl ⟨Finset.mem_insert.2 (Or.inl hxv), Finset.mem_insert_of_mem hA⟩
                · exact Or.inr ⟨Finset.mem_insert.2 (Or.inl hxv), Finset.mem_insert_of_mem hB⟩
            · rcases Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hxv, Finset.mem_univ x⟩) with hA | hB
              · refine Or.inl ⟨Finset.mem_insert_of_mem hA, ?_⟩
                by_cases hyv : y = v; · exact Finset.mem_insert.2 (Or.inl hyv)
                exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩)).resolve_right
                  fun hB => hno x hA y hB hxy)
              · refine Or.inr ⟨Finset.mem_insert_of_mem hB, ?_⟩
                by_cases hyv : y = v; · exact Finset.mem_insert.2 (Or.inl hyv)
                exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_univ y⟩)).resolve_left
                  fun hA => hno y hA x hB hxy.symm)
          have hse := card_edgesIn_union_eq G X Y hcov
          rw [hXY_un, edgesIn_univ, hXY_int, card_edgesIn_singleton] at hse
          have hX4 : 4 ≤ X.card := card_add_three_le_of_deg_ge (Finset.mem_insert_of_mem ha0) (hdeg3 a0) fun w hw => by
            by_cases hwv : w = v; · exact Finset.mem_insert.2 (Or.inl hwv)
            exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hwv, Finset.mem_univ w⟩)).resolve_right
              fun hB => hno a0 ha0 w hB hw)
          have hY4 : 4 ≤ Y.card := card_add_three_le_of_deg_ge (Finset.mem_insert_of_mem hb0) (hdeg3 b0) fun w hw => by
            by_cases hwv : w = v; · exact Finset.mem_insert.2 (Or.inl hwv)
            exact Finset.mem_insert_of_mem ((Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hwv, Finset.mem_univ w⟩)).resolve_left
              fun hA => hno w hA b0 hb0 hw.symm)
          by_cases hX_d : 2 * X.card - 1 ≤ (edgesIn G X).card
          · exact hside_k X hX4 (by omega) (by simpa using hX_d)
          · exact hside_k Y hY4 (by omega) (by simp; omega)
        · obtain ⟨A, B, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, hun, hno⟩ :=
            partition_of_not_isConnectedSet G Finset.univ (Finset.card_pos.1 (by rw [Finset.card_univ]; omega)) hconn
          have hcov : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := fun x y hxy => by
            rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ x) with hx1 | hx2 <;>
            rcases Finset.mem_union.1 (hun ▸ Finset.mem_univ y) with hy1 | hy2
            · exact Or.inl ⟨hx1, hy1⟩
            · exact (hno x hx1 y hy2 hxy).elim
            · exact (hno y hy1 x hx2 hxy.symm).elim
            · exact Or.inr ⟨hx2, hy2⟩
          have hse := card_edgesIn_union_eq G A B hcov
          rw [hun, edgesIn_univ, Finset.disjoint_iff_inter_eq_empty.1 hAB, card_edgesIn_empty] at hse
          have hsc : A.card + B.card = Fintype.card V := by
            have := Finset.card_union_of_disjoint hAB; rw [hun, Finset.card_univ] at this; exact this.symm
          have hA4 : 4 ≤ A.card := card_add_three_le_of_deg_ge ha0 (hdeg3 a0) fun w hw =>
            (Finset.mem_union.1 (hun ▸ Finset.mem_univ w)).resolve_right fun hB => hno a0 ha0 w hB hw
          have hB4 : 4 ≤ B.card := card_add_three_le_of_deg_ge hb0 (hdeg3 b0) fun w hw =>
            (Finset.mem_union.1 (hun ▸ Finset.mem_univ w)).resolve_left fun hA => hno w hA b0 hb0 hw.symm
          by_cases hA_d : 2 * A.card - 1 ≤ (edgesIn G A).card
          · exact hside_k A hA4 (by omega) (by simpa using hA_d)
          · exact hside_k B hB4 (by omega) (by omega)

/-! ### Branch Helpers for Watkins–Mesner -/

lemma branch_degK_ge_three {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : IsThreeConnected G)
    {K : Finset V} {u w a z : V}
    (hbound : ∀ x ∈ K, ∀ y : V, G.Adj x y → y ∈ K ∨ y = u ∨ y = w ∨ (x = a ∧ y = z)) :
    ∀ y ∈ K.erase a, 3 ≤ (G.neighborFinset y ∩ (K ∪ {u, w})).card := fun y hy => by
  have hy_a : y ≠ a := (Finset.mem_erase.1 hy).1
  have hyK : y ∈ K := (Finset.mem_erase.1 hy).2
  have heq : G.neighborFinset y ∩ (K ∪ {u, w}) = G.neighborFinset y := by
    ext t; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_iff_left_iff_imp]
    intro hyt
    rcases hbound y hyK t hyt with h | h | h | ⟨h1, _⟩
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (by simp [h])
    · exact Finset.mem_union_right _ (by simp [h])
    · exact (hy_a h1).elim
  rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
  exact three_le_degree_of_isThreeConnected h3 y

lemma branch_m1_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : IsThreeConnected G)
    {K : Finset V} {u w a z : V} (hm1 : K.card = 1) (haK : a ∈ K)
    (hbound : ∀ x ∈ K, ∀ y : V, G.Adj x y → y ∈ K ∨ y = u ∨ y = w ∨ (x = a ∧ y = z)) :
    K = {a} ∧ G.Adj u a ∧ G.Adj w a := by
  have hKeq : K = {a} := by
    rcases Finset.card_eq_one.1 hm1 with ⟨x, hx⟩
    have : a = x := Finset.mem_singleton.1 (hx ▸ haK); rwa [this]
  have hsub : G.neighborFinset a ⊆ {u, w, z} := fun y hy => by
    have hadj := (SimpleGraph.mem_neighborFinset G a y).1 hy
    rcases hbound a haK y hadj with h | h | h | ⟨_, h⟩
    · rw [hKeq] at h; exact (G.ne_of_adj hadj (Finset.mem_singleton.1 h).symm).elim
    · simp [h]
    · simp [h]
    · simp [h]
  have hdeg := three_le_degree_of_isThreeConnected h3 a
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  have hle : ({u, w, z} : Finset V).card ≤ 3 := Finset.card_le_three
  have heq : G.neighborFinset a = {u, w, z} := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact ⟨hKeq, ((SimpleGraph.mem_neighborFinset G a u).1 (heq.symm ▸ by simp)).symm,
    ((SimpleGraph.mem_neighborFinset G a w).1 (heq.symm ▸ by simp)).symm⟩

lemma branch_d0_m1_adj_uw {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : IsThreeConnected G)
    {K : Finset V} {u w a z : V} (huK : u ∉ K) (hwK : w ∉ K)
    (hm1 : K.card = 1) (haK : a ∈ K)
    (hbound : ∀ x ∈ K, ∀ y : V, G.Adj x y → y ∈ K ∨ y = u ∨ y = w ∨ (x = a ∧ y = z))
    (heF : (edgesIn G (K ∪ {u, w})).card = 2 * K.card + 1) :
    G.Adj u w := by
  have hKeq : K = {a} := (branch_m1_adj h3 hm1 haK hbound).1
  by_contra hnuw
  have hsub : edgesIn G (K ∪ {u, w}) ⊆ {s(u, a), s(w, a)} := fun e he => by
    rw [mem_edgesIn] at he
    induction e using Sym2.ind with | _ x y =>
    have hx := he.2 x (by simp); have hy := he.2 y (by simp)
    simp only [hKeq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (G.loopless.irrefl _ he.1).elim
    · simp [Sym2.eq_swap]
    · simp [Sym2.eq_swap]
    · simp
    · exact (G.loopless.irrefl _ he.1).elim
    · exact (hnuw he.1).elim
    · simp
    · exact (hnuw he.1.symm).elim
    · exact (G.loopless.irrefl _ he.1).elim
  have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

/-- Generic `dᵢ = 0` lower bound `1 ≤ |goodSet G ∩ K|` given external paths `r_uw, r_ua, r_wa`
avoiding `K ∪ {u, w}` internally (with `z ∈ r_uw.support`). -/
lemma branch_good_ge_one_d0 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHyp n) (h3 : IsThreeConnected G)
    {K : Finset V} {u w a z : V}
    (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z) (huK : u ∉ K) (hwK : w ∉ K) (hzK : z ∉ K)
    (haK : a ∈ K) (haz : G.Adj a z) (hlt : K.card + 3 < n)
    (hbound : ∀ x ∈ K, ∀ y : V, G.Adj x y → y ∈ K ∨ y = u ∨ y = w ∨ (x = a ∧ y = z))
    (heF : (edgesIn G (K ∪ {u, w})).card = 2 * K.card + 1)
    (r_uw : G.Walk u w) (hruw : r_uw.IsPath)
    (hruw_int : ∀ x ∈ r_uw.support, x ∈ K ∪ {u, w} → x = u ∨ x = w) (hz_r : z ∈ r_uw.support)
    (r_ua : G.Walk u a) (hrua : r_ua.IsPath)
    (hrua_int : ∀ x ∈ r_ua.support, x ∈ K ∪ {u, w} → x = u ∨ x = a) (hrua_len : 2 ≤ r_ua.length)
    (r_wa : G.Walk w a) (hrwa : r_wa.IsPath)
    (hrwa_int : ∀ x ∈ r_wa.support, x ∈ K ∪ {u, w} → x = w ∨ x = a) (hrwa_len : 2 ≤ r_wa.length) :
    4 ≤ (goodSet G ∩ (K ∪ {u, w})).card ∨ 1 ≤ (goodSet G ∩ K).card := by
  by_cases hm1 : K.card = 1
  · right
    obtain ⟨_, hua, hwa⟩ := branch_m1_adj h3 hm1 haK hbound
    have hadj_uw : G.Adj u w := branch_d0_m1_adj_uw h3 huK hwK hm1 haK hbound heF
    have hga : IsGoodVertex G a := isGoodVertex_m1_of_two_paths huw huz hwz hua.symm hwa.symm haz
      r_uw (.cons hadj_uw.symm .nil) hruw (by rw [Walk.isPath_def]; simp [huw.symm])
      (by have := two_le_length_of_mem_interior r_uw hz_r huz.symm hwz.symm; simp; omega)
      (fun x _ hx2 => by simp at hx2; exact hx2.symm)
      (fun hm => by rcases hruw_int a hm (Finset.mem_union_left _ haK) with h | h <;> [exact huK (h ▸ haK); exact hwK (h ▸ haK)])
      (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => hwK (h ▸ haK), fun h => huK (h ▸ haK)⟩) hz_r
    exact Finset.card_pos.2 ⟨a, Finset.mem_inter.2 ⟨(mem_goodSet G a).2 hga, haK⟩⟩
  · have hm2 : 2 ≤ K.card := by have := Finset.card_pos.2 ⟨a, haK⟩; omega
    have hres := good_of_addApex_d0 ih huw huK hwK haK hm2 hlt heF
      (branch_degK_ge_three h3 hbound) r_uw hruw hruw_int (t_a := z) hz_r
      (fun hm => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;> [exact hzK h; exact huz h.symm; exact hwz h.symm])
      haz r_ua hrua hrua_int hrua_len r_wa hrwa hrwa_int hrwa_len none
    exact hres.imp id (fun h => h.1)

/-- Exact edge count for Type I (`B₁ = {u}, B₂ = {w}`): `e(G) + 2s₀ = 3 + f₁ + f₂ + f₃`. -/
lemma branch_edge_count_type1 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h3 : IsThreeConnected G)
    {z a₁ a₂ a₃ : V} (W : WMDecompG G z a₁ a₂ a₃)
    (hz_n : G.neighborFinset z = {a₁, a₂, a₃})
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (hB1 : W.B₁.card = 1) (hB2 : W.B₂.card = 1) :
    W.B₁ = {W.u₁} ∧ W.B₂ = {W.w₁} ∧ W.u₁ ≠ W.w₁ ∧
    W.u₁ = W.u₂ ∧ W.u₂ = W.u₃ ∧ W.w₁ = W.w₂ ∧ W.w₂ = W.w₃ ∧
    W.K₁.card + W.K₂.card + W.K₃.card + 3 = Fintype.card V ∧
    G.edgeFinset.card + 2 * (if G.Adj W.u₁ W.w₁ then 1 else 0) =
      3 + (edgesIn G (W.K₁ ∪ {W.u₁, W.w₁})).card +
          (edgesIn G (W.K₂ ∪ {W.u₁, W.w₁})).card +
          (edgesIn G (W.K₃ ∪ {W.u₁, W.w₁})).card := by
  have hB1_eq : W.B₁ = {W.u₁} := by
    rcases Finset.card_eq_one.1 hB1 with ⟨x, hx⟩
    have : W.u₁ = x := Finset.mem_singleton.1 (hx ▸ W.hu₁); rwa [this]
  have hB2_eq : W.B₂ = {W.w₁} := by
    rcases Finset.card_eq_one.1 hB2 with ⟨x, hx⟩
    have : W.w₁ = x := Finset.mem_singleton.1 (hx ▸ W.hw₁); rwa [this]
  have huw : W.u₁ ≠ W.w₁ := fun h => Finset.disjoint_left.1 W.hB12 W.hu₁ (h ▸ W.hw₁)
  obtain ⟨hu12, hu23⟩ := (W.hB₁_shape.resolve_right fun h => by have := h.1.1; omega).2
  obtain ⟨hw12, hw23⟩ := (W.hB₂_shape.resolve_right fun h => by have := h.1.1; omega).2
  have hz_ne_u : z ≠ W.u₁ := not_mem_of_eq_mem W.hzB₁ W.hu₁
  have hz_ne_w : z ≠ W.w₁ := not_mem_of_eq_mem W.hzB₂ W.hw₁
  let F₁ : Finset V := W.K₁ ∪ {W.u₁, W.w₁}
  let F₂ : Finset V := W.K₂ ∪ {W.u₁, W.w₁}
  let F₃ : Finset V := W.K₃ ∪ {W.u₁, W.w₁}
  have hcov_v : W.K₁ ∪ W.K₂ ∪ W.K₃ ∪ {W.u₁, W.w₁, z} = Finset.univ := by
    ext v; simp only [Finset.mem_univ, iff_true]
    by_contra hnv
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnv
    rcases hnv with ⟨⟨⟨hn1, hn2⟩, hn3⟩, hnu, hnw, hnz⟩
    obtain ⟨pw, _, hpwS⟩ := (h3.2 W.u₁ W.w₁).2 v (by simp [hnu, hnw]) z (by simp [hz_ne_u, hz_ne_w])
    let T : Finset V := W.K₁ ∪ W.K₂ ∪ W.K₃ ∪ {z}
    obtain ⟨y, hy, q, _, hqsub, hqfirst⟩ := first_hit_in_set pw (T : Set V) (Finset.mem_union_right _ (by simp))
    cases hrev : q.reverse with
    | nil => exact (by simp [T, hn1, hn2, hn3, hnz] : v ∉ T) (by simpa [T] using hy)
    | @cons _ r _ hyr _ =>
      have hr_q : r ∈ q.support := by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
      have hr_nT : r ∉ T := fun hm => G.ne_of_adj hyr (hqfirst r hr_q hm).symm
      have hr_nu : r ≠ W.u₁ := fun h => hpwS r (hqsub r hr_q) (by simp [h])
      have hr_nw : r ≠ W.w₁ := fun h => hpwS r (hqsub r hr_q) (by simp [h])
      simp only [T, Finset.mem_coe, Finset.mem_union, Finset.mem_singleton] at hy
      rcases hy with ((h1 | h2) | h3') | hyz
      · rcases W.hbound₁ y h1 r hyr with h | h | h | ⟨_, h⟩
        · exact hr_nT (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        · exact hr_nu h
        · exact hr_nw h
        · exact hr_nT (Finset.mem_union_right _ (by simp [h]))
      · rcases W.hbound₂ y h2 r hyr with h | h | h | ⟨_, h⟩
        · exact hr_nT (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        · exact hr_nu (hu12 ▸ h)
        · exact hr_nw (hw12 ▸ h)
        · exact hr_nT (Finset.mem_union_right _ (by simp [h]))
      · rcases W.hbound₃ y h3' r hyr with h | h | h | ⟨_, h⟩
        · exact hr_nT (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        · exact hr_nu ((hu12.trans hu23) ▸ h)
        · exact hr_nw ((hw12.trans hw23) ▸ h)
        · exact hr_nT (Finset.mem_union_right _ (by simp [h]))
      · have hrn : r ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z r).2 (hyz ▸ hyr)
        rw [hz_n] at hrn; simp only [Finset.mem_insert, Finset.mem_singleton] at hrn
        rcases hrn with rfl | rfl | rfl
        · exact hr_nT (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ W.hK₁_a)))
        · exact hr_nT (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ W.hK₂_a)))
        · exact hr_nT (Finset.mem_union_left _ (Finset.mem_union_right _ W.hK₃_a))
  have hu_nK₁ : W.u₁ ∉ W.K₁ := fun h => Finset.disjoint_left.1 W.hK₁B₁ h W.hu₁
  have hw_nK₁ : W.w₁ ∉ W.K₁ := fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁
  have hu_nK₂ : W.u₁ ∉ W.K₂ := fun h => Finset.disjoint_left.1 W.hK₂B₁ h W.hu₁
  have hw_nK₂ : W.w₁ ∉ W.K₂ := fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁
  have hu_nK₃ : W.u₁ ∉ W.K₃ := fun h => Finset.disjoint_left.1 W.hK₃B₁ h W.hu₁
  have hw_nK₃ : W.w₁ ∉ W.K₃ := fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁
  have hcard_v : W.K₁.card + W.K₂.card + W.K₃.card + 3 = Fintype.card V := by
    have hdisj1 : Disjoint (W.K₁ ∪ W.K₂) W.K₃ := Finset.disjoint_union_left.2 ⟨W.hK13, W.hK23⟩
    have hdisj2 : Disjoint (W.K₁ ∪ W.K₂ ∪ W.K₃) ({W.u₁, W.w₁, z} : Finset V) :=
      Finset.disjoint_left.2 fun x hx1 hx2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        simp only [Finset.mem_union] at hx1
        rcases hx2 with rfl | rfl | rfl <;> rcases hx1 with (h | h) | h <;> first
          | exact hu_nK₁ h | exact hu_nK₂ h | exact hu_nK₃ h
          | exact hw_nK₁ h | exact hw_nK₂ h | exact hw_nK₃ h
          | exact W.hzK₁ h | exact W.hzK₂ h | exact W.hzK₃ h
    have h3c : ({W.u₁, W.w₁, z} : Finset V).card = 3 := by simp [huw, hz_ne_u.symm, hz_ne_w.symm]
    have hc := congrArg Finset.card hcov_v
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_union_of_disjoint W.hK12, h3c, Finset.card_univ] at hc
    exact hc
  have hz_deg : G.degree z = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hz_n]; simp [h12, h13, h23]
  have hdel := card_edgesIn_univ_erase_eq G z
  let S : Finset V := Finset.univ.erase z
  have hun_er : S = F₁ ∪ F₂ ∪ F₃ := by
    ext v; simp only [S, F₁, F₂, F₃, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hvz; have hv := hcov_v ▸ Finset.mem_univ v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv; tauto
    · rintro ((((h | h | h) | (h | h | h)) | (h | h | h))) <;> first
        | exact fun e => W.hzK₁ (e ▸ h) | exact fun e => W.hzK₂ (e ▸ h) | exact fun e => W.hzK₃ (e ▸ h)
        | exact fun e => hz_ne_u (e.symm.trans h) | exact fun e => hz_ne_w (e.symm.trans h)
  have hsub_S : edgesIn G F₁ ∪ edgesIn G F₂ ∪ edgesIn G F₃ = edgesIn G S := by
    ext e; simp only [Finset.mem_union]
    constructor
    · rintro ((h | h) | h) <;> (
        rw [mem_edgesIn] at h ⊢
        exact ⟨h.1, fun t ht => hun_er.symm ▸ by simp [h.2 t ht]⟩)
    · intro he; rw [mem_edgesIn] at he
      induction e using Sym2.ind with | _ x y =>
      have hyz : y ≠ z := (Finset.mem_erase.1 (he.2 y (by simp))).1
      have mk : ∀ (T : Finset V), x ∈ T → y ∈ T → s(x, y) ∈ edgesIn G T := fun T hx hy =>
        (mem_edgesIn G T _).2 ⟨he.1, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> assumption⟩
      by_cases hx1 : x ∈ W.K₁
      · rcases W.hbound₁ x hx1 y he.1 with h | h | h | ⟨_, h⟩
        · exact Or.inl (Or.inl (mk F₁ (Finset.mem_union_left _ hx1) (Finset.mem_union_left _ h)))
        · exact Or.inl (Or.inl (mk F₁ (Finset.mem_union_left _ hx1) (Finset.mem_union_right _ (by simp [h]))))
        · exact Or.inl (Or.inl (mk F₁ (Finset.mem_union_left _ hx1) (Finset.mem_union_right _ (by simp [h]))))
        · exact (hyz h).elim
      by_cases hx2 : x ∈ W.K₂
      · rcases W.hbound₂ x hx2 y he.1 with h | h | h | ⟨_, h⟩
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_left _ hx2) (Finset.mem_union_left _ h)))
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_left _ hx2) (Finset.mem_union_right _ (by simp [← hu12, h]))))
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_left _ hx2) (Finset.mem_union_right _ (by simp [← hw12, h]))))
        · exact (hyz h).elim
      by_cases hx3 : x ∈ W.K₃
      · rcases W.hbound₃ x hx3 y he.1 with h | h | h | ⟨_, h⟩
        · exact Or.inr (mk F₃ (Finset.mem_union_left _ hx3) (Finset.mem_union_left _ h))
        · exact Or.inr (mk F₃ (Finset.mem_union_left _ hx3) (Finset.mem_union_right _ (by simp [← hu23, ← hu12, h])))
        · exact Or.inr (mk F₃ (Finset.mem_union_left _ hx3) (Finset.mem_union_right _ (by simp [← hw23, ← hw12, h])))
        · exact (hyz h).elim
      have hx_uw : x ∈ ({W.u₁, W.w₁} : Finset V) := by
        have := hun_er ▸ he.2 x (by simp); simp only [F₁, F₂, F₃, Finset.mem_union] at this; tauto
      have hym : y ∈ F₁ ∪ F₂ ∪ F₃ := hun_er ▸ he.2 y (by simp)
      simp only [F₁, F₂, F₃, Finset.mem_union] at hym
      rcases hym with ((hy1 | hyuw) | (hy2 | hyuw)) | (hy3 | hyuw)
      · exact Or.inl (Or.inl (mk F₁ (Finset.mem_union_right _ hx_uw) (Finset.mem_union_left _ hy1)))
      · exact Or.inl (Or.inl (mk F₁ (Finset.mem_union_right _ hx_uw) (Finset.mem_union_right _ hyuw)))
      · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_right _ hx_uw) (Finset.mem_union_left _ hy2)))
      · exact Or.inl (Or.inl (mk F₁ (Finset.mem_union_right _ hx_uw) (Finset.mem_union_right _ hyuw)))
      · exact Or.inr (mk F₃ (Finset.mem_union_right _ hx_uw) (Finset.mem_union_left _ hy3))
      · exact Or.inl (Or.inl (mk F₁ (Finset.mem_union_right _ hx_uw) (Finset.mem_union_right _ hyuw)))
  have hI12 : edgesIn G F₁ ∩ edgesIn G F₂ = edgesIn G {W.u₁, W.w₁} := by
    rw [edgesIn_inter]; congr 1; ext v; simp only [F₁, F₂, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ => by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (Finset.disjoint_left.1 W.hK12 h1 h2).elim
      · exact h2
      · exact h1
      · exact h1, fun h => ⟨Or.inr h, Or.inr h⟩⟩
  have hI12_3 : (edgesIn G F₁ ∪ edgesIn G F₂) ∩ edgesIn G F₃ = edgesIn G {W.u₁, W.w₁} := by
    rw [Finset.union_inter_distrib_right, edgesIn_inter, edgesIn_inter]
    have h13 : F₁ ∩ F₃ = {W.u₁, W.w₁} := by
      ext v; simp only [F₁, F₃, Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (Finset.disjoint_left.1 W.hK13 h1 h2).elim
        · exact h2
        · exact h1
        · exact h1, fun h => ⟨Or.inr h, Or.inr h⟩⟩
    have h23' : F₂ ∩ F₃ = {W.u₁, W.w₁} := by
      ext v; simp only [F₂, F₃, Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (Finset.disjoint_left.1 W.hK23 h1 h2).elim
        · exact h2
        · exact h1
        · exact h1, fun h => ⟨Or.inr h, Or.inr h⟩⟩
    rw [h13, h23', Finset.union_idempotent]
  have hc1 := Finset.card_union_add_card_inter (edgesIn G F₁) (edgesIn G F₂)
  have hc2 := Finset.card_union_add_card_inter (edgesIn G F₁ ∪ edgesIn G F₂) (edgesIn G F₃)
  rw [hI12, card_edgesIn_pair G huw] at hc1
  rw [hsub_S, hI12_3, card_edgesIn_pair G huw] at hc2
  rw [card_edgeFinset_induce_eq_card_edgesIn, hz_deg] at hdel
  exact ⟨hB1_eq, hB2_eq, huw, hu12, hu23, hw12, hw23, hcard_v, by
    dsimp only [F₁, F₂, F₃, S] at hc1 hc2; omega⟩

/-- Exact edge count for Type II (`3 ≤ B₁.card`, `B₂ = {w}`):
`e(G) + s = 3 + e(S₀) + f₁ + f₂ + f₃`! -/
lemma branch_edge_count_type2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a₁ a₂ a₃ : V} (W : WMDecompG G z a₁ a₂ a₃)
    (hz_n : G.neighborFinset z = {a₁, a₂, a₃})
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h31 : 3 ≤ W.B₁.card) (hB2 : W.B₂.card = 1) :
    let D := Finset.univ \ (W.B₁ ∪ {W.w₁} ∪ W.K₁ ∪ W.K₂ ∪ W.K₃ ∪ {z})
    let B1s := W.B₁ ∪ D
    let S0 := B1s ∪ {W.w₁}
    let s := (if G.Adj W.u₁ W.w₁ then 1 else 0) +
             (if G.Adj W.u₂ W.w₁ then 1 else 0) +
             (if G.Adj W.u₃ W.w₁ then 1 else 0)
    W.B₂ = {W.w₁} ∧ W.w₁ = W.w₂ ∧ W.w₂ = W.w₃ ∧
    W.u₁ ≠ W.u₂ ∧ W.u₁ ≠ W.u₃ ∧ W.u₂ ≠ W.u₃ ∧
    Disjoint W.B₁ D ∧ W.w₁ ∉ B1s ∧ z ∉ B1s ∧
    Disjoint B1s W.K₁ ∧ Disjoint B1s W.K₂ ∧ Disjoint B1s W.K₃ ∧
    (∀ x ∈ B1s, ∀ y : V, G.Adj x y → y ∈ B1s ∨ y = W.w₁ ∨ x = W.u₁ ∨ x = W.u₂ ∨ x = W.u₃) ∧
    B1s.card + W.K₁.card + W.K₂.card + W.K₃.card + 2 = Fintype.card V ∧
    G.edgeFinset.card + s =
      3 + (edgesIn G S0).card +
          (edgesIn G (W.K₁ ∪ {W.u₁, W.w₁})).card +
          (edgesIn G (W.K₂ ∪ {W.u₂, W.w₁})).card +
          (edgesIn G (W.K₃ ∪ {W.u₃, W.w₁})).card := by
  intro D B1s S0 s
  have hB2_eq : W.B₂ = {W.w₁} := by
    rcases Finset.card_eq_one.1 hB2 with ⟨x, hx⟩
    have : W.w₁ = x := Finset.mem_singleton.1 (hx ▸ W.hw₁); rwa [this]
  obtain ⟨hw12, hw23⟩ := (W.hB₂_shape.resolve_right fun h => by have := h.1.1; omega).2
  obtain ⟨_, hu12, hu13, hu23⟩ := W.hB₁_shape.resolve_left fun h => by omega
  have hBD : Disjoint W.B₁ D := Finset.disjoint_left.2 fun x hx1 hx2 =>
    (Finset.mem_sdiff.1 hx2).2 (by simp [hx1])
  have hw_nB1s : W.w₁ ∉ B1s := fun hm => by
    rcases Finset.mem_union.1 hm with h | h
    · exact Finset.disjoint_left.1 W.hB12 h W.hw₁
    · exact (Finset.mem_sdiff.1 h).2 (by simp)
  have hz_nB1s : z ∉ B1s := fun hm => by
    rcases Finset.mem_union.1 hm with h | h
    · exact W.hzB₁ h
    · exact (Finset.mem_sdiff.1 h).2 (by simp)
  have hdisjK : ∀ (K : Finset V), Disjoint K W.B₁ → (K ⊆ W.K₁ ∪ W.K₂ ∪ W.K₃) → Disjoint B1s K :=
    fun K hKB hKsub => Finset.disjoint_left.2 fun x hx1 hxK => by
      rcases Finset.mem_union.1 hx1 with hB | hD
      · exact Finset.disjoint_left.1 hKB hxK hB
      · have := (Finset.mem_sdiff.1 hD).2
        have hkm := hKsub hxK; simp only [Finset.mem_union] at hkm; simp at this; tauto
  have hDK₁ := hdisjK W.K₁ W.hK₁B₁ (fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hDK₂ := hdisjK W.K₂ W.hK₂B₁ (fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hDK₃ := hdisjK W.K₃ W.hK₃B₁ (fun _ h => Finset.mem_union_right _ h)
  have hbound_B1s : ∀ x ∈ B1s, ∀ y : V, G.Adj x y →
      y ∈ B1s ∨ y = W.w₁ ∨ x = W.u₁ ∨ x = W.u₂ ∨ x = W.u₃ := fun x hx y hxy => by
    by_cases hy : y ∈ B1s; · exact Or.inl hy
    by_cases hyw : y = W.w₁; · exact Or.inr (Or.inl hyw)
    have hym : y ∈ W.K₁ ∪ W.K₂ ∪ W.K₃ ∪ {z} := by
      have : y ∉ D := fun h => hy (Finset.mem_union_right _ h)
      simp only [D, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not, Finset.mem_union,
        Finset.mem_singleton] at this
      simp only [B1s, Finset.mem_union] at hy
      simp only [Finset.mem_union, Finset.mem_singleton]; tauto
    simp only [Finset.mem_union, Finset.mem_singleton] at hym
    rcases hym with ((hy1 | hy2) | hy3) | hyz
    · rcases W.hbound₁ y hy1 x hxy.symm with h | h | h | ⟨_, h⟩
      · exact (Finset.disjoint_left.1 hDK₁ hx h).elim
      · exact Or.inr (Or.inr (Or.inl h))
      · exact (hw_nB1s (h ▸ hx)).elim
      · exact (hz_nB1s (h ▸ hx)).elim
    · rcases W.hbound₂ y hy2 x hxy.symm with h | h | h | ⟨_, h⟩
      · exact (Finset.disjoint_left.1 hDK₂ hx h).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact (hw_nB1s (hw12 ▸ h ▸ hx)).elim
      · exact (hz_nB1s (h ▸ hx)).elim
    · rcases W.hbound₃ y hy3 x hxy.symm with h | h | h | ⟨_, h⟩
      · exact (Finset.disjoint_left.1 hDK₃ hx h).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact (hw_nB1s ((hw12.trans hw23) ▸ h ▸ hx)).elim
      · exact (hz_nB1s (h ▸ hx)).elim
    · have hxn : x ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z x).2 (hyz ▸ hxy.symm)
      rw [hz_n] at hxn; simp only [Finset.mem_insert, Finset.mem_singleton] at hxn
      rcases hxn with rfl | rfl | rfl
      · exact (Finset.disjoint_left.1 hDK₁ hx W.hK₁_a).elim
      · exact (Finset.disjoint_left.1 hDK₂ hx W.hK₂_a).elim
      · exact (Finset.disjoint_left.1 hDK₃ hx W.hK₃_a).elim
  have hcov_v : B1s ∪ W.K₁ ∪ W.K₂ ∪ W.K₃ ∪ {W.w₁, z} = Finset.univ := by
    ext v; simp only [B1s, D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, iff_true]
    by_cases h : v ∈ W.B₁ ∨ v = W.w₁ ∨ v ∈ W.K₁ ∨ v ∈ W.K₂ ∨ v ∈ W.K₃ ∨ v = z <;> tauto
  have hcard_v : B1s.card + W.K₁.card + W.K₂.card + W.K₃.card + 2 = Fintype.card V := by
    have hwz : W.w₁ ≠ z := (not_mem_of_eq_mem W.hzB₂ W.hw₁).symm
    have hd2 : Disjoint (B1s ∪ W.K₁) W.K₂ := Finset.disjoint_union_left.2 ⟨hDK₂, W.hK12⟩
    have hd3 : Disjoint (B1s ∪ W.K₁ ∪ W.K₂) W.K₃ :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨hDK₃, W.hK13⟩, W.hK23⟩
    have hd4 : Disjoint (B1s ∪ W.K₁ ∪ W.K₂ ∪ W.K₃) ({W.w₁, z} : Finset V) :=
      Finset.disjoint_left.2 fun x hx1 hx2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        simp only [Finset.mem_union] at hx1
        rcases hx2 with rfl | rfl <;> rcases hx1 with ((h | h) | h) | h <;> first
          | exact hw_nB1s h | exact hz_nB1s h
          | exact Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁ | exact W.hzK₁ h
          | exact Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁ | exact W.hzK₂ h
          | exact Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁ | exact W.hzK₃ h
    have hc := congrArg Finset.card hcov_v
    rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
        Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hDK₁,
        Finset.card_pair hwz, Finset.card_univ] at hc
    exact hc
  let F₁ : Finset V := W.K₁ ∪ {W.u₁, W.w₁}
  let F₂ : Finset V := W.K₂ ∪ {W.u₂, W.w₁}
  let F₃ : Finset V := W.K₃ ∪ {W.u₃, W.w₁}
  let S : Finset V := Finset.univ.erase z
  have hun_er : S = S0 ∪ F₁ ∪ F₂ ∪ F₃ := by
    ext v; simp only [S, S0, F₁, F₂, F₃, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hvz; have hv := hcov_v ▸ Finset.mem_univ v
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv; tauto
    · rintro (((((h | h) | (h | h | h)) | (h | h | h)) | (h | h | h)))
      · exact fun e => hz_nB1s (mem_of_eq_mem e.symm h)
      · exact fun e => W.hzB₂ (mem_of_eq_mem (e.symm.trans h) W.hw₁)
      · exact fun e => W.hzK₁ (mem_of_eq_mem e.symm h)
      · exact fun e => W.hzB₁ (mem_of_eq_mem (e.symm.trans h) W.hu₁)
      · exact fun e => W.hzB₂ (mem_of_eq_mem (e.symm.trans h) W.hw₁)
      · exact fun e => W.hzK₂ (mem_of_eq_mem e.symm h)
      · exact fun e => W.hzB₁ (mem_of_eq_mem (e.symm.trans h) W.hu₂)
      · exact fun e => W.hzB₂ (mem_of_eq_mem (e.symm.trans h) W.hw₁)
      · exact fun e => W.hzK₃ (mem_of_eq_mem e.symm h)
      · exact fun e => W.hzB₁ (mem_of_eq_mem (e.symm.trans h) W.hu₃)
      · exact fun e => W.hzB₂ (mem_of_eq_mem (e.symm.trans h) W.hw₁)
  have hz_deg : G.degree z = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hz_n]; simp [h12, h13, h23]
  have hdel := card_edgesIn_univ_erase_eq G z
  rw [card_edgeFinset_induce_eq_card_edgesIn, hz_deg] at hdel
  have hsub_E : edgesIn G S0 ∪ edgesIn G F₁ ∪ edgesIn G F₂ ∪ edgesIn G F₃ = edgesIn G S := by
    ext e; simp only [Finset.mem_union]
    constructor
    · rintro (((h | h) | h) | h) <;> (
        rw [mem_edgesIn] at h ⊢
        exact ⟨h.1, fun t ht => hun_er.symm ▸ by simp [h.2 t ht]⟩)
    · intro he; rw [mem_edgesIn] at he
      induction e using Sym2.ind with | _ x y =>
      have hxz : x ≠ z := (Finset.mem_erase.1 (he.2 x (by simp))).1
      have hyz : y ≠ z := (Finset.mem_erase.1 (he.2 y (by simp))).1
      have mk : ∀ (T : Finset V), x ∈ T → y ∈ T → s(x, y) ∈ edgesIn G T := fun T hx hy =>
        (mem_edgesIn G T _).2 ⟨he.1, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> assumption⟩
      by_cases hx1 : x ∈ W.K₁
      · rcases W.hbound₁ x hx1 y he.1 with h | h | h | ⟨_, h⟩
        · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_left _ hx1) (Finset.mem_union_left _ h))))
        · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_left _ hx1) (Finset.mem_union_right _ (by simp [h])))))
        · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_left _ hx1) (Finset.mem_union_right _ (by simp [h])))))
        · exact (hyz h).elim
      by_cases hx2 : x ∈ W.K₂
      · rcases W.hbound₂ x hx2 y he.1 with h | h | h | ⟨_, h⟩
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_left _ hx2) (Finset.mem_union_left _ h)))
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_left _ hx2) (Finset.mem_union_right _ (by simp [h]))))
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_left _ hx2) (Finset.mem_union_right _ (by simp [← hw12, h]))))
        · exact (hyz h).elim
      by_cases hx3 : x ∈ W.K₃
      · rcases W.hbound₃ x hx3 y he.1 with h | h | h | ⟨_, h⟩
        · exact Or.inr (mk F₃ (Finset.mem_union_left _ hx3) (Finset.mem_union_left _ h))
        · exact Or.inr (mk F₃ (Finset.mem_union_left _ hx3) (Finset.mem_union_right _ (by simp [h])))
        · exact Or.inr (mk F₃ (Finset.mem_union_left _ hx3) (Finset.mem_union_right _ (by simp [← hw23, ← hw12, h])))
        · exact (hyz h).elim
      have hxS0 : x ∈ S0 := by
        have hm := hun_er ▸ he.2 x (by simp)
        simp only [S0, F₁, F₂, F₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with (((h | h) | (h | h | h)) | (h | h | h)) | (h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact (hx1 h).elim
        · exact Or.inl (Finset.mem_union_left _ (by rw [h]; exact W.hu₁))
        · exact Or.inr h
        · exact (hx2 h).elim
        · exact Or.inl (Finset.mem_union_left _ (by rw [h]; exact W.hu₂))
        · exact Or.inr h
        · exact (hx3 h).elim
        · exact Or.inl (Finset.mem_union_left _ (by rw [h]; exact W.hu₃))
        · exact Or.inr h
      by_cases hy1 : y ∈ W.K₁
      · rcases W.hbound₁ y hy1 x he.1.symm with h | h | h | ⟨_, h⟩
        · exact (hx1 h).elim
        · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_right _ (by simp [h])) (Finset.mem_union_left _ hy1))))
        · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_right _ (by simp [h])) (Finset.mem_union_left _ hy1))))
        · exact (hxz h).elim
      by_cases hy2 : y ∈ W.K₂
      · rcases W.hbound₂ y hy2 x he.1.symm with h | h | h | ⟨_, h⟩
        · exact (hx2 h).elim
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_right _ (by simp [h])) (Finset.mem_union_left _ hy2)))
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_right _ (by simp [← hw12, h])) (Finset.mem_union_left _ hy2)))
        · exact (hxz h).elim
      by_cases hy3 : y ∈ W.K₃
      · rcases W.hbound₃ y hy3 x he.1.symm with h | h | h | ⟨_, h⟩
        · exact (hx3 h).elim
        · exact Or.inr (mk F₃ (Finset.mem_union_right _ (by simp [h])) (Finset.mem_union_left _ hy3))
        · exact Or.inr (mk F₃ (Finset.mem_union_right _ (by simp [← hw23, ← hw12, h])) (Finset.mem_union_left _ hy3))
        · exact (hxz h).elim
      have hyS0 : y ∈ S0 := by
        have hm := hun_er ▸ he.2 y (by simp)
        simp only [S0, F₁, F₂, F₃, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with (((h | h) | (h | h | h)) | (h | h | h)) | (h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · exact (hy1 h).elim
        · exact Or.inl (Finset.mem_union_left _ (by rw [h]; exact W.hu₁))
        · exact Or.inr h
        · exact (hy2 h).elim
        · exact Or.inl (Finset.mem_union_left _ (by rw [h]; exact W.hu₂))
        · exact Or.inr h
        · exact (hy3 h).elim
        · exact Or.inl (Finset.mem_union_left _ (by rw [h]; exact W.hu₃))
        · exact Or.inr h
      exact Or.inl (Or.inl (Or.inl (mk S0 hxS0 hyS0)))
  have hI_S0F : ∀ (K : Finset V) (u : V), Disjoint B1s K → u ∈ B1s →
      edgesIn G S0 ∩ edgesIn G (K ∪ {u, W.w₁}) = edgesIn G {u, W.w₁} := fun K u hDK huB => by
    rw [edgesIn_inter]; congr 1; ext v
    simp only [S0, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (Finset.disjoint_left.1 hDK h1 h2).elim
      · exact h2
      · exact Or.inr h1
      · exact h2,
      fun h => by
        rcases h with rfl | rfl
        · exact ⟨Or.inl huB, Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inr rfl, Or.inr (Or.inr rfl)⟩⟩
  have hI_FF : ∀ (Ki Kj : Finset V) (ui uj : V), Disjoint Ki Kj → ui ≠ uj →
      ui ∈ B1s → uj ∈ B1s → Disjoint B1s Ki → Disjoint B1s Kj → W.w₁ ∉ Ki → W.w₁ ∉ Kj →
      (Ki ∪ {ui, W.w₁}) ∩ (Kj ∪ {uj, W.w₁}) = {W.w₁} := fun Ki Kj ui uj hKij huiuj hui huj hDi hDj hwKi hwKj => by
    ext v; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => by
      rcases h1 with h1 | (h1u | h1w) <;> rcases h2 with h2 | (h2u | h2w)
      · exact (Finset.disjoint_left.1 hKij h1 h2).elim
      · exact (Finset.disjoint_left.1 hDi (mem_of_eq_mem h2u huj) h1).elim
      · exact (hwKi (mem_of_eq_mem h2w.symm h1)).elim
      · exact (Finset.disjoint_left.1 hDj (mem_of_eq_mem h1u hui) h2).elim
      · exact (huiuj (h1u.symm.trans h2u)).elim
      · exact (hw_nB1s (mem_of_eq_mem (h2w.symm.trans h1u) hui)).elim
      · exact (hwKj (mem_of_eq_mem h1w.symm h2)).elim
      · exact (hw_nB1s (mem_of_eq_mem (h1w.symm.trans h2u) huj)).elim
      · exact h1w,
      fun hv => by rw [hv]; exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩⟩
  have hI_1 : edgesIn G S0 ∩ edgesIn G F₁ = edgesIn G {W.u₁, W.w₁} :=
    hI_S0F W.K₁ W.u₁ hDK₁ (Finset.mem_union_left _ W.hu₁)
  have hI_2 : (edgesIn G S0 ∪ edgesIn G F₁) ∩ edgesIn G F₂ = edgesIn G {W.u₂, W.w₁} := by
    rw [Finset.union_inter_distrib_right, hI_S0F W.K₂ W.u₂ hDK₂ (Finset.mem_union_left _ W.hu₂),
        edgesIn_inter, hI_FF W.K₁ W.K₂ W.u₁ W.u₂ W.hK12 hu12
          (Finset.mem_union_left _ W.hu₁) (Finset.mem_union_left _ W.hu₂) hDK₁ hDK₂
          (fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁),
        edgesIn_singleton_empty, Finset.union_empty]
  have hI_3 : (edgesIn G S0 ∪ edgesIn G F₁ ∪ edgesIn G F₂) ∩ edgesIn G F₃ = edgesIn G {W.u₃, W.w₁} := by
    rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        hI_S0F W.K₃ W.u₃ hDK₃ (Finset.mem_union_left _ W.hu₃), edgesIn_inter, edgesIn_inter,
        hI_FF W.K₁ W.K₃ W.u₁ W.u₃ W.hK13 hu13
          (Finset.mem_union_left _ W.hu₁) (Finset.mem_union_left _ W.hu₃) hDK₁ hDK₃
          (fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁),
        hI_FF W.K₂ W.K₃ W.u₂ W.u₃ W.hK23 hu23
          (Finset.mem_union_left _ W.hu₂) (Finset.mem_union_left _ W.hu₃) hDK₂ hDK₃
          (fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁) (fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁),
        edgesIn_singleton_empty, Finset.union_empty, Finset.union_empty]
  have hc1 := Finset.card_union_add_card_inter (edgesIn G S0) (edgesIn G F₁)
  have hc2 := Finset.card_union_add_card_inter (edgesIn G S0 ∪ edgesIn G F₁) (edgesIn G F₂)
  have hc3 := Finset.card_union_add_card_inter (edgesIn G S0 ∪ edgesIn G F₁ ∪ edgesIn G F₂) (edgesIn G F₃)
  rw [hI_1, card_edgesIn_pair G (show W.u₁ ≠ W.w₁ from fun h => hw_nB1s (h ▸ Finset.mem_union_left _ W.hu₁))] at hc1
  rw [hI_2, card_edgesIn_pair G (show W.u₂ ≠ W.w₁ from fun h => hw_nB1s (h ▸ Finset.mem_union_left _ W.hu₂))] at hc2
  rw [hI_3, card_edgesIn_pair G (show W.u₃ ≠ W.w₁ from fun h => hw_nB1s (h ▸ Finset.mem_union_left _ W.hu₃))] at hc3
  rw [show edgesIn G (Finset.univ.erase z) = edgesIn G S from rfl, ← hsub_E] at hdel
  exact ⟨hB2_eq, hw12, hw23, hu12, hu13, hu23, hBD, hw_nB1s, hz_nB1s, hDK₁, hDK₂, hDK₃, hbound_B1s, hcard_v, by dsimp only [F₁, F₂, F₃, s] at hc1 hc2 hc3 hdel ⊢; omega⟩

/-- Exact edge count for Type III (`3 ≤ B₁.card`, `3 ≤ B₂.card`):
`e(G) = 3 + e(B₁) + e(B₂) + f₁ + f₂ + f₃`! -/
lemma branch_edge_count_type3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {z a₁ a₂ a₃ : V} (W : WMDecompG G z a₁ a₂ a₃)
    (hz_n : G.neighborFinset z = {a₁, a₂, a₃})
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (h31 : 3 ≤ W.B₁.card) (h32 : 3 ≤ W.B₂.card) :
    W.B₁.card + W.B₂.card + W.K₁.card + W.K₂.card + W.K₃.card + 1 = Fintype.card V ∧
    G.edgeFinset.card =
      3 + (edgesIn G W.B₁).card + (edgesIn G W.B₂).card +
          (edgesIn G (W.K₁ ∪ {W.u₁, W.w₁})).card +
          (edgesIn G (W.K₂ ∪ {W.u₂, W.w₂})).card +
          (edgesIn G (W.K₃ ∪ {W.u₃, W.w₃})).card := by
  obtain ⟨hun, hcr⟩ := W.htype3_clean h31 h32
  obtain ⟨_, hu12, hu13, hu23⟩ := W.hB₁_shape.resolve_left fun h => by omega
  obtain ⟨_, hw12, hw13, hw23⟩ := W.hB₂_shape.resolve_left fun h => by omega
  have hcard_v : W.B₁.card + W.B₂.card + W.K₁.card + W.K₂.card + W.K₃.card + 1 = Fintype.card V := by
    have hd1 : Disjoint (W.B₁ ∪ W.B₂) W.K₁ := Finset.disjoint_union_left.2 ⟨W.hK₁B₁.symm, W.hK₁B₂.symm⟩
    have hd2 : Disjoint (W.B₁ ∪ W.B₂ ∪ W.K₁) W.K₂ :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨W.hK₂B₁.symm, W.hK₂B₂.symm⟩, W.hK12⟩
    have hd3 : Disjoint (W.B₁ ∪ W.B₂ ∪ W.K₁ ∪ W.K₂) W.K₃ :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
        ⟨Finset.disjoint_union_left.2 ⟨W.hK₃B₁.symm, W.hK₃B₂.symm⟩, W.hK13⟩, W.hK23⟩
    have hc := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint W.hB12,
        Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hc
    have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨z⟩
    omega
  let F₁ : Finset V := W.K₁ ∪ {W.u₁, W.w₁}
  let F₂ : Finset V := W.K₂ ∪ {W.u₂, W.w₂}
  let F₃ : Finset V := W.K₃ ∪ {W.u₃, W.w₃}
  let S : Finset V := Finset.univ.erase z
  have hz_deg : G.degree z = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hz_n]; simp [h12, h13, h23]
  have hdel := card_edgesIn_univ_erase_eq G z
  rw [card_edgeFinset_induce_eq_card_edgesIn, hz_deg] at hdel
  have hdisj_e : ∀ (A B : Finset V), (∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, x = y) →
      Disjoint (edgesIn G A) (edgesIn G B) := fun A B h1 =>
    Finset.disjoint_left.2 fun e he1 he2 => by
      rw [mem_edgesIn] at he1 he2
      induction e using Sym2.ind with | _ x y =>
      exact G.ne_of_adj he1.1 (h1 x (Finset.mem_inter.2 ⟨he1.2 x (by simp), he2.2 x (by simp)⟩)
        y (Finset.mem_inter.2 ⟨he1.2 y (by simp), he2.2 y (by simp)⟩))
  have hsub_all : edgesIn G W.B₁ ∪ edgesIn G W.B₂ ∪ edgesIn G F₁ ∪ edgesIn G F₂ ∪ edgesIn G F₃ = edgesIn G S := by
    ext e; simp only [Finset.mem_union]
    constructor
    · rintro ((((h | h) | h) | h) | h)
      · rw [mem_edgesIn] at h ⊢
        exact ⟨h.1, fun t ht => Finset.mem_erase.2 ⟨fun e' => W.hzB₁ (mem_of_eq_mem e'.symm (h.2 t ht)), Finset.mem_univ t⟩⟩
      · rw [mem_edgesIn] at h ⊢
        exact ⟨h.1, fun t ht => Finset.mem_erase.2 ⟨fun e' => W.hzB₂ (mem_of_eq_mem e'.symm (h.2 t ht)), Finset.mem_univ t⟩⟩
      · rw [mem_edgesIn] at h ⊢
        refine ⟨h.1, fun t ht => Finset.mem_erase.2 ⟨fun e' => ?_, Finset.mem_univ t⟩⟩
        rcases Finset.mem_union.1 (h.2 t ht) with ht' | ht'
        · exact W.hzK₁ (mem_of_eq_mem e'.symm ht')
        · rcases Finset.mem_insert.1 ht' with h1 | h2
          · exact W.hzB₁ (mem_of_eq_mem (e'.symm.trans h1) W.hu₁)
          · exact W.hzB₂ (mem_of_eq_mem (e'.symm.trans (Finset.mem_singleton.1 h2)) W.hw₁)
      · rw [mem_edgesIn] at h ⊢
        refine ⟨h.1, fun t ht => Finset.mem_erase.2 ⟨fun e' => ?_, Finset.mem_univ t⟩⟩
        rcases Finset.mem_union.1 (h.2 t ht) with ht' | ht'
        · exact W.hzK₂ (mem_of_eq_mem e'.symm ht')
        · rcases Finset.mem_insert.1 ht' with h1 | h2
          · exact W.hzB₁ (mem_of_eq_mem (e'.symm.trans h1) W.hu₂)
          · exact W.hzB₂ (mem_of_eq_mem (e'.symm.trans (Finset.mem_singleton.1 h2)) W.hw₂)
      · rw [mem_edgesIn] at h ⊢
        refine ⟨h.1, fun t ht => Finset.mem_erase.2 ⟨fun e' => ?_, Finset.mem_univ t⟩⟩
        rcases Finset.mem_union.1 (h.2 t ht) with ht' | ht'
        · exact W.hzK₃ (mem_of_eq_mem e'.symm ht')
        · rcases Finset.mem_insert.1 ht' with h1 | h2
          · exact W.hzB₁ (mem_of_eq_mem (e'.symm.trans h1) W.hu₃)
          · exact W.hzB₂ (mem_of_eq_mem (e'.symm.trans (Finset.mem_singleton.1 h2)) W.hw₃)
    · intro he; rw [mem_edgesIn] at he
      induction e using Sym2.ind with | _ x y =>
      have hxz : x ≠ z := (Finset.mem_erase.1 (he.2 x (by simp))).1
      have hyz : y ≠ z := (Finset.mem_erase.1 (he.2 y (by simp))).1
      have mk : ∀ (T : Finset V), x ∈ T → y ∈ T → s(x, y) ∈ edgesIn G T := fun T hx hy =>
        (mem_edgesIn G T _).2 ⟨he.1, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> assumption⟩
      have hxm : x ∈ W.B₁ ∪ W.B₂ ∪ W.K₁ ∪ W.K₂ ∪ W.K₃ := hun.symm ▸ Finset.mem_erase.2 ⟨hxz, Finset.mem_univ x⟩
      have hym : y ∈ W.B₁ ∪ W.B₂ ∪ W.K₁ ∪ W.K₂ ∪ W.K₃ := hun.symm ▸ Finset.mem_erase.2 ⟨hyz, Finset.mem_univ y⟩
      simp only [Finset.mem_union] at hxm hym
      rcases hxm with (((hx | hx) | hx) | hx) | hx
      · rcases hym with (((hy | hy) | hy) | hy) | hy
        · exact Or.inl (Or.inl (Or.inl (Or.inl (mk W.B₁ hx hy))))
        · rcases hcr x hx y hy he.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp)))))
          · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))))
          · exact Or.inr (mk F₃ (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp)))
        · rcases W.hbound₁ y hy x he.1.symm with h | h | h | ⟨_, h⟩
          · exact (Finset.disjoint_left.1 W.hK₁B₁ h hx).elim
          · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_right _ (by simp [h])) (Finset.mem_union_left _ hy))))
          · exact (Finset.disjoint_left.1 W.hB12 hx (h ▸ W.hw₁)).elim
          · exact (hxz h).elim
        · rcases W.hbound₂ y hy x he.1.symm with h | h | h | ⟨_, h⟩
          · exact (Finset.disjoint_left.1 W.hK₂B₁ h hx).elim
          · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_right _ (by simp [h])) (Finset.mem_union_left _ hy)))
          · exact (Finset.disjoint_left.1 W.hB12 hx (h ▸ W.hw₂)).elim
          · exact (hxz h).elim
        · rcases W.hbound₃ y hy x he.1.symm with h | h | h | ⟨_, h⟩
          · exact (Finset.disjoint_left.1 W.hK₃B₁ h hx).elim
          · exact Or.inr (mk F₃ (Finset.mem_union_right _ (by simp [h])) (Finset.mem_union_left _ hy))
          · exact (Finset.disjoint_left.1 W.hB12 hx (h ▸ W.hw₃)).elim
          · exact (hxz h).elim
      · rcases hym with (((hy | hy) | hy) | hy) | hy
        · rcases hcr y hy x hx he.1.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp)))))
          · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))))
          · exact Or.inr (mk F₃ (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (mk W.B₂ hx hy))))
        · rcases W.hbound₁ y hy x he.1.symm with h | h | h | ⟨_, h⟩
          · exact (Finset.disjoint_left.1 W.hK₁B₂ h hx).elim
          · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₁) hx).elim
          · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_right _ (by simp [h])) (Finset.mem_union_left _ hy))))
          · exact (hxz h).elim
        · rcases W.hbound₂ y hy x he.1.symm with h | h | h | ⟨_, h⟩
          · exact (Finset.disjoint_left.1 W.hK₂B₂ h hx).elim
          · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₂) hx).elim
          · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_right _ (by simp [h])) (Finset.mem_union_left _ hy)))
          · exact (hxz h).elim
        · rcases W.hbound₃ y hy x he.1.symm with h | h | h | ⟨_, h⟩
          · exact (Finset.disjoint_left.1 W.hK₃B₂ h hx).elim
          · exact (Finset.disjoint_left.1 W.hB12 (h ▸ W.hu₃) hx).elim
          · exact Or.inr (mk F₃ (Finset.mem_union_right _ (by simp [h])) (Finset.mem_union_left _ hy))
          · exact (hxz h).elim
      · rcases W.hbound₁ x hx y he.1 with h | h | h | ⟨_, h⟩
        · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_left _ hx) (Finset.mem_union_left _ h))))
        · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_left _ hx) (Finset.mem_union_right _ (by simp [h])))))
        · exact Or.inl (Or.inl (Or.inr (mk F₁ (Finset.mem_union_left _ hx) (Finset.mem_union_right _ (by simp [h])))))
        · exact (hyz h).elim
      · rcases W.hbound₂ x hx y he.1 with h | h | h | ⟨_, h⟩
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_left _ hx) (Finset.mem_union_left _ h)))
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_left _ hx) (Finset.mem_union_right _ (by simp [h]))))
        · exact Or.inl (Or.inr (mk F₂ (Finset.mem_union_left _ hx) (Finset.mem_union_right _ (by simp [h]))))
        · exact (hyz h).elim
      · rcases W.hbound₃ x hx y he.1 with h | h | h | ⟨_, h⟩
        · exact Or.inr (mk F₃ (Finset.mem_union_left _ hx) (Finset.mem_union_left _ h))
        · exact Or.inr (mk F₃ (Finset.mem_union_left _ hx) (Finset.mem_union_right _ (by simp [h])))
        · exact Or.inr (mk F₃ (Finset.mem_union_left _ hx) (Finset.mem_union_right _ (by simp [h])))
        · exact (hyz h).elim
  have hdisj_BF : ∀ (B K : Finset V) (u w : V), Disjoint K B → w ∉ B →
      Disjoint (edgesIn G B) (edgesIn G (K ∪ {u, w})) := fun B K u w hKB hwB =>
    hdisj_e B (K ∪ {u, w}) fun x hx y hy => by
      have hx1 := (Finset.mem_inter.1 hx).1; have hx2 := (Finset.mem_inter.1 hx).2
      have hy1 := (Finset.mem_inter.1 hy).1; have hy2 := (Finset.mem_inter.1 hy).2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx2 hy2
      have hxu : x = u := hx2.elim (fun h => (Finset.disjoint_left.1 hKB h hx1).elim)
        (fun h => h.elim id (fun h => (hwB (h ▸ hx1)).elim))
      have hyu : y = u := hy2.elim (fun h => (Finset.disjoint_left.1 hKB h hy1).elim)
        (fun h => h.elim id (fun h => (hwB (h ▸ hy1)).elim))
      exact hxu.trans hyu.symm
  have hdisj_FF : ∀ (Ki Kj : Finset V) (ui wi uj wj : V), Disjoint Ki Kj →
      Disjoint Ki W.B₁ → Disjoint Ki W.B₂ → Disjoint Kj W.B₁ → Disjoint Kj W.B₂ →
      ui ∈ W.B₁ → uj ∈ W.B₁ → wi ∈ W.B₂ → wj ∈ W.B₂ → ui ≠ uj → wi ≠ wj →
      Disjoint (edgesIn G (Ki ∪ {ui, wi})) (edgesIn G (Kj ∪ {uj, wj})) :=
    fun Ki Kj ui wi uj wj hKij hKi1 hKi2 hKj1 hKj2 hui huj hwi hwj huij hwij =>
      Finset.disjoint_left.2 fun e he1 he2 => by
        have hmem : ∀ t, t ∈ Ki ∪ {ui, wi} → t ∈ Kj ∪ {uj, wj} → False := fun t ht1 ht2 => by
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
          rcases ht1 with h1 | rfl | rfl <;> rcases ht2 with h2 | heq | heq
          · exact Finset.disjoint_left.1 hKij h1 h2
          · exact Finset.disjoint_left.1 hKi1 h1 (heq ▸ huj)
          · exact Finset.disjoint_left.1 hKi2 h1 (heq ▸ hwj)
          · exact Finset.disjoint_left.1 hKj1 h2 hui
          · exact huij heq
          · exact Finset.disjoint_left.1 W.hB12 hui (heq ▸ hwj)
          · exact Finset.disjoint_left.1 hKj2 h2 hwi
          · exact Finset.disjoint_left.1 W.hB12 (heq ▸ huj) hwi
          · exact hwij heq
        rw [mem_edgesIn] at he1 he2
        induction e using Sym2.ind with | _ x _ =>
        exact hmem x (he1.2 x (by simp)) (he2.2 x (by simp))
  have hd_B12 : Disjoint (edgesIn G W.B₁) (edgesIn G W.B₂) :=
    hdisj_e W.B₁ W.B₂ fun x hx => (Finset.disjoint_left.1 W.hB12 (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 hx).2).elim
  have hd_F1 : Disjoint (edgesIn G W.B₁ ∪ edgesIn G W.B₂) (edgesIn G F₁) :=
    Finset.disjoint_union_left.2 ⟨hdisj_BF W.B₁ W.K₁ W.u₁ W.w₁ W.hK₁B₁ (fun h => Finset.disjoint_left.1 W.hB12 h W.hw₁),
      by dsimp only [F₁]; rw [show ({W.u₁, W.w₁} : Finset V) = {W.w₁, W.u₁} by ext; simp [or_comm]]
         exact hdisj_BF W.B₂ W.K₁ W.w₁ W.u₁ W.hK₁B₂ (fun h => Finset.disjoint_left.1 W.hB12 W.hu₁ h)⟩
  have hd_F2 : Disjoint (edgesIn G W.B₁ ∪ edgesIn G W.B₂ ∪ edgesIn G F₁) (edgesIn G F₂) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hdisj_BF W.B₁ W.K₂ W.u₂ W.w₂ W.hK₂B₁ (fun h => Finset.disjoint_left.1 W.hB12 h W.hw₂),
       by dsimp only [F₂]; rw [show ({W.u₂, W.w₂} : Finset V) = {W.w₂, W.u₂} by ext; simp [or_comm]]
          exact hdisj_BF W.B₂ W.K₂ W.w₂ W.u₂ W.hK₂B₂ (fun h => Finset.disjoint_left.1 W.hB12 W.hu₂ h)⟩,
      hdisj_FF W.K₁ W.K₂ W.u₁ W.w₁ W.u₂ W.w₂ W.hK12 W.hK₁B₁ W.hK₁B₂ W.hK₂B₁ W.hK₂B₂
        W.hu₁ W.hu₂ W.hw₁ W.hw₂ hu12 hw12⟩
  have hd_F3 : Disjoint (edgesIn G W.B₁ ∪ edgesIn G W.B₂ ∪ edgesIn G F₁ ∪ edgesIn G F₂) (edgesIn G F₃) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2
      ⟨hdisj_BF W.B₁ W.K₃ W.u₃ W.w₃ W.hK₃B₁ (fun h => Finset.disjoint_left.1 W.hB12 h W.hw₃),
       by dsimp only [F₃]; rw [show ({W.u₃, W.w₃} : Finset V) = {W.w₃, W.u₃} by ext; simp [or_comm]]
          exact hdisj_BF W.B₂ W.K₃ W.w₃ W.u₃ W.hK₃B₂ (fun h => Finset.disjoint_left.1 W.hB12 W.hu₃ h)⟩,
      hdisj_FF W.K₁ W.K₃ W.u₁ W.w₁ W.u₃ W.w₃ W.hK13 W.hK₁B₁ W.hK₁B₂ W.hK₃B₁ W.hK₃B₂
        W.hu₁ W.hu₃ W.hw₁ W.hw₃ hu13 hw13⟩,
      hdisj_FF W.K₂ W.K₃ W.u₂ W.w₂ W.u₃ W.w₃ W.hK23 W.hK₂B₁ W.hK₂B₂ W.hK₃B₁ W.hK₃B₂
        W.hu₂ W.hu₃ W.hw₂ W.hw₃ hu23 hw23⟩
  have hcard_S := congrArg Finset.card hsub_all
  rw [Finset.card_union_of_disjoint hd_F3, Finset.card_union_of_disjoint hd_F2,
      Finset.card_union_of_disjoint hd_F1, Finset.card_union_of_disjoint hd_B12] at hcard_S
  exact ⟨hcard_v, by dsimp only [F₁, F₂, F₃, S] at hcard_S hdel; omega⟩

/-- Rotate a `WMDecompG` cyclically `(1, 2, 3) ↦ (2, 3, 1)` so branch 1 can stand for any branch. -/
def WMDecompG.rot {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {z a₁ a₂ a₃ : V} (W : WMDecompG G z a₁ a₂ a₃) : WMDecompG G z a₂ a₃ a₁ where
  B₁ := W.B₁; B₂ := W.B₂
  K₁ := W.K₂; K₂ := W.K₃; K₃ := W.K₁
  u₁ := W.u₂; u₂ := W.u₃; u₃ := W.u₁
  w₁ := W.w₂; w₂ := W.w₃; w₃ := W.w₁
  p₁ := W.p₂; p₂ := W.p₃; p₃ := W.p₁
  hzB₁ := W.hzB₁; hzB₂ := W.hzB₂
  hzK₁ := W.hzK₂; hzK₂ := W.hzK₃; hzK₃ := W.hzK₁
  hB₁_ne := W.hB₁_ne; hB₂_ne := W.hB₂_ne; hB12 := W.hB12
  hK₁_a := W.hK₂_a; hK₂_a := W.hK₃_a; hK₃_a := W.hK₁_a
  hK12 := W.hK23; hK13 := W.hK12.symm; hK23 := W.hK13.symm
  hK₁B₁ := W.hK₂B₁; hK₁B₂ := W.hK₂B₂; hK₂B₁ := W.hK₃B₁; hK₂B₂ := W.hK₃B₂
  hK₃B₁ := W.hK₁B₁; hK₃B₂ := W.hK₁B₂
  hu₁ := W.hu₂; hu₂ := W.hu₃; hu₃ := W.hu₁
  hw₁ := W.hw₂; hw₂ := W.hw₃; hw₃ := W.hw₁
  hB₁_shape := W.hB₁_shape.imp (fun ⟨hc, h1, h2⟩ => ⟨hc, h2, (h1.trans h2).symm⟩)
    (fun ⟨h2c, h1, h2, h3⟩ => ⟨h2c, h3, h1.symm, h2.symm⟩)
  hB₂_shape := W.hB₂_shape.imp (fun ⟨hc, h1, h2⟩ => ⟨hc, h2, (h1.trans h2).symm⟩)
    (fun ⟨h2c, h1, h2, h3⟩ => ⟨h2c, h3, h1.symm, h2.symm⟩)
  hp₁_path := W.hp₂_path; hp₂_path := W.hp₃_path; hp₃_path := W.hp₁_path
  ha₁_p₁ := W.ha₂_p₂; ha₂_p₂ := W.ha₃_p₃; ha₃_p₃ := W.ha₁_p₁
  hp₁_in := W.hp₂_in; hp₂_in := W.hp₃_in; hp₃_in := W.hp₁_in
  hbound₁ := W.hbound₂; hbound₂ := W.hbound₃; hbound₃ := W.hbound₁
  htype3_clean := fun h31 h32 => by
    obtain ⟨hun, hcr⟩ := W.htype3_clean h31 h32
    refine ⟨by rw [← hun]; ext v; simp only [Finset.mem_union]; tauto,
      fun x hx y hy hxy => by rcases hcr x hx y hy hxy with h | h | h <;> tauto⟩

/-- In a 3-connected graph `G`, if a branch `F = K ∪ {u, w}` (`2 ≤ |K|`, `¬ G.Adj u w`) is not
2-connected, then either `u` or `w` has a unique neighbor `c ∈ K` (`c ≠ a`); moreover, if `w` has
unique neighbor `c ∈ K` and `u` has `≥ 2` neighbors in `K`, then `K ∪ {u}` is 2-connected. -/
lemma branch_structure_nonadj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : IsThreeConnected G)
    {K : Finset V} {u w a z : V}
    (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z) (huK : u ∉ K) (hwK : w ∉ K) (hzK : z ∉ K)
    (haK : a ∈ K) (hm2 : 2 ≤ K.card) (hnsuw : ¬ G.Adj u w)
    (p : G.Walk u w) (hp_in : ∀ x ∈ p.support, x = u ∨ x = w ∨ x ∈ K)
    (hbound : ∀ x ∈ K, ∀ y : V, G.Adj x y → y ∈ K ∨ y = u ∨ y = w ∨ (x = a ∧ y = z)) :
    IsTwoConnectedSet G (K ∪ {u, w}) ∨
    (∃ c ∈ K, c ≠ a ∧ G.neighborFinset w ∩ K = {c} ∧
      (IsTwoConnectedSet G (K ∪ {u}) ∨ ∃ d ∈ K, d ≠ a ∧ G.neighborFinset u ∩ K = {d})) ∨
    (∃ d ∈ K, d ≠ a ∧ G.neighborFinset u ∩ K = {d} ∧ IsTwoConnectedSet G (K ∪ {w})) := by
  let F : Finset V := K ∪ {u, w}
  have hno_2cut : ∀ (p0 q0 : V) (B : Finset V), p0 ≠ q0 → B.Nonempty → p0 ∉ B → q0 ∉ B →
      (∃ out : V, out ∉ B ∧ out ≠ p0 ∧ out ≠ q0) →
      (∀ x ∈ B, ∀ y : V, G.Adj x y → y ∈ B ∨ y = p0 ∨ y = q0) → False := by
    intro p0 q0 B hpq ⟨b, hb⟩ hpB hqB ⟨out, houtB, houtp, houtq⟩ hbd
    obtain ⟨pw, _, hpw⟩ := (h3.2 p0 q0).2 b (by simp [show b ≠ p0 from fun h => hpB (h ▸ hb), show b ≠ q0 from fun h => hqB (h ▸ hb)])
      out (by simp [houtp, houtq])
    obtain ⟨y, hy, r, _, hrsub, hrfirst⟩ := first_hit_in_set pw (Bᶜ : Set V) houtB
    cases hrev : r.reverse with
    | nil => exact (hy hb).elim
    | @cons _ s _ hys _ =>
      have hs_r : s ∈ r.support := by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
      have hsB : s ∈ B := by by_contra hn; exact G.ne_of_adj hys (hrfirst s hs_r hn).symm
      rcases hbd s hsB y hys.symm with h | h | h
      · exact (hy h).elim
      · exact hpw y (hrsub y (Walk.end_mem_support r)) (by simp [h])
      · exact hpw y (hrsub y (Walk.end_mem_support r)) (by simp [h])
  have hK_to_u : ∀ {x : V}, x ∈ K → HasPathIn G ((K ∪ {u} : Finset V) : Set V) x u := by
    intro x hxK
    obtain ⟨pw, _, hpw⟩ := (h3.2 w z).2 x (by simp [show x ≠ w from fun h => hwK (h ▸ hxK),
      show x ≠ z from fun h => hzK (h ▸ hxK)]) u (by simp [huw, huz])
    obtain ⟨y, hy, r, _, hrsub, hrfirst⟩ := first_hit_in_set pw (Kᶜ : Set V) huK
    have hyu : y = u := by
      cases hrev : r.reverse with
      | nil => exact (hy hxK).elim
      | @cons _ s _ hys _ =>
        have hs_r : s ∈ r.support := by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
        have hsK : s ∈ K := by by_contra hn; exact G.ne_of_adj hys (hrfirst s hs_r hn).symm
        rcases hbound s hsK y hys.symm with h | h | h | ⟨_, h⟩
        · exact (hy h).elim
        · exact h
        · exact (hpw y (hrsub y (Walk.end_mem_support r)) (by simp [h])).elim
        · exact (hpw y (hrsub y (Walk.end_mem_support r)) (by simp [h])).elim
    exact HasPathIn.of_walk (r.copy rfl hyu) fun t ht => by
      rw [Walk.support_copy] at ht
      by_cases htK : t ∈ K
      · exact Finset.mem_union_left _ htK
      · exact Finset.mem_union_right _ (by simp [(hrfirst t ht htK).trans hyu])
  have hK_to_w : ∀ {x : V}, x ∈ K → HasPathIn G ((K ∪ {w} : Finset V) : Set V) x w := by
    intro x hxK
    obtain ⟨pw, _, hpw⟩ := (h3.2 u z).2 x (by simp [show x ≠ u from fun h => huK (h ▸ hxK),
      show x ≠ z from fun h => hzK (h ▸ hxK)]) w (by simp [huw.symm, hwz])
    obtain ⟨y, hy, r, _, hrsub, hrfirst⟩ := first_hit_in_set pw (Kᶜ : Set V) hwK
    have hyw : y = w := by
      cases hrev : r.reverse with
      | nil => exact (hy hxK).elim
      | @cons _ s _ hys _ =>
        have hs_r : s ∈ r.support := by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
        have hsK : s ∈ K := by by_contra hn; exact G.ne_of_adj hys (hrfirst s hs_r hn).symm
        rcases hbound s hsK y hys.symm with h | h | h | ⟨_, h⟩
        · exact (hy h).elim
        · exact (hpw y (hrsub y (Walk.end_mem_support r)) (by simp [h])).elim
        · exact h
        · exact (hpw y (hrsub y (Walk.end_mem_support r)) (by simp [h])).elim
    exact HasPathIn.of_walk (r.copy rfl hyw) fun t ht => by
      rw [Walk.support_copy] at ht
      by_cases htK : t ∈ K
      · exact Finset.mem_union_left _ htK
      · exact Finset.mem_union_right _ (by simp [(hrfirst t ht htK).trans hyw])
  have hconn_Ku : IsConnectedSet G ((K ∪ {u} : Finset V) : Set V) := by
    refine ⟨⟨u, by simp⟩, fun x hx y hy => ?_⟩
    have to_u : ∀ t ∈ K ∪ {u}, HasPathIn G ((K ∪ {u} : Finset V) : Set V) t u := fun t ht => by
      simp only [Finset.mem_union, Finset.mem_singleton] at ht
      rcases ht with hK | rfl
      · exact hK_to_u hK
      · exact HasPathIn.of_walk .nil (by simp)
    exact (to_u x hx).trans (to_u y hy).symm
  have hconn_Kw : IsConnectedSet G ((K ∪ {w} : Finset V) : Set V) := by
    refine ⟨⟨w, by simp⟩, fun x hx y hy => ?_⟩
    have to_w : ∀ t ∈ K ∪ {w}, HasPathIn G ((K ∪ {w} : Finset V) : Set V) t w := fun t ht => by
      simp only [Finset.mem_union, Finset.mem_singleton] at ht
      rcases ht with hK | rfl
      · exact hK_to_w hK
      · exact HasPathIn.of_walk .nil (by simp)
    exact (to_w x hx).trans (to_w y hy).symm
  have hconn_F : IsConnectedSet G (F : Set V) := by
    refine ⟨⟨u, by simp [F]⟩, fun x hx y hy => ?_⟩
    have hsub_u : ((K ∪ {u} : Finset V) : Set V) ⊆ (F : Set V) := fun t ht => by
      simp only [F, Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto
    have to_u : ∀ t ∈ F, HasPathIn G (F : Set V) t u := fun t ht => by
      simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with hK | rfl | rfl
      · exact (hK_to_u hK).mono hsub_u
      · exact HasPathIn.of_walk .nil (by simp [F])
      · exact HasPathIn.of_walk p.reverse fun s hs => by
          rw [Walk.support_reverse, List.mem_reverse] at hs
          rcases hp_in s hs with rfl | rfl | hK <;> simp [F, *]
    exact (to_u x hx).trans (to_u y hy).symm
  have huniq_step : ∀ {r s : V}, r ∈ ({u, w} : Finset V) → s ∈ ({u, w} : Finset V) → r ≠ s →
      (∃ c ∈ K, G.Adj r c) →
      ∀ {X Y : Finset V} {v : V}, v ∈ K → X ∪ Y = F.erase v → Disjoint X Y →
        (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) → r ∈ X → s ∈ Y →
        (X = {r} → ∃ c ∈ K, c ≠ a ∧ G.neighborFinset r ∩ K = {c}) := by
    intro r s hr_uw hs_uw hrs ⟨c0, hc0K, hrc0⟩ X Y v hvK hunXY hdXY hnoXY hrX hsY hXr
    have hrv : G.Adj r v := by
      have hc0_eq : c0 = v := by
        by_contra hne
        have hc0F : c0 ∈ F.erase v := Finset.mem_erase.2 ⟨hne, Finset.mem_union_left _ hc0K⟩
        rcases Finset.mem_union.1 (hunXY ▸ hc0F) with hX | hY
        · rw [hXr, Finset.mem_singleton] at hX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw
          rcases hr_uw with rfl | rfl <;> [exact huK (hX ▸ hc0K); exact hwK (hX ▸ hc0K)]
        · exact hnoXY r hrX c0 hY hrc0
      exact hc0_eq ▸ hrc0
    have hnb : G.neighborFinset r ∩ K = {v} := by
      ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
      exact ⟨fun ⟨hrx, hxK⟩ => by
        by_contra hxv
        rcases Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨hxv, Finset.mem_union_left _ hxK⟩) with hX | hY
        · rw [hXr, Finset.mem_singleton] at hX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw
          rcases hr_uw with rfl | rfl <;> [exact huK (hX ▸ hxK); exact hwK (hX ▸ hxK)]
        · exact hnoXY r hrX x hY hrx, fun h => h ▸ ⟨hrv, hvK⟩⟩
    have hva : v ≠ a := by
      intro hva_eq
      subst hva_eq
      have hY_rem : (Y.erase s).Nonempty := by
        have hne : (K.erase v).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem haK]; omega)
        rcases hne with ⟨k, hk⟩
        have hkF : k ∈ F.erase v := Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hk).1, Finset.mem_union_left _ (Finset.mem_of_mem_erase hk)⟩
        have hkY : k ∈ Y := (Finset.mem_union.1 (hunXY ▸ hkF)).resolve_left fun hX => by
          rw [hXr, Finset.mem_singleton] at hX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw
          rcases hr_uw with rfl | rfl <;> [exact huK (hX ▸ Finset.mem_of_mem_erase hk); exact hwK (hX ▸ Finset.mem_of_mem_erase hk)]
        exact ⟨k, Finset.mem_erase.2 ⟨fun h => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs_uw
          rcases hs_uw with rfl | rfl <;> [exact huK (h ▸ Finset.mem_of_mem_erase hk); exact hwK (h ▸ Finset.mem_of_mem_erase hk)], hkY⟩⟩
      have hsz : s ≠ z := by simp only [Finset.mem_insert, Finset.mem_singleton] at hs_uw; rcases hs_uw with rfl | rfl <;> [exact huz; exact hwz]
      have hrz : r ≠ z := by simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw; rcases hr_uw with rfl | rfl <;> [exact huz; exact hwz]
      have haz : v ≠ z := fun h => hzK (h ▸ haK)
      have hs_na : s ≠ v := fun h => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs_uw
        rcases hs_uw with rfl | rfl <;> [exact huK (h ▸ haK); exact hwK (h ▸ haK)]
      exact hno_2cut v s (Y.erase s) hs_na.symm hY_rem
        (fun hm => (Finset.mem_erase.1 (hunXY ▸ Finset.mem_union_right X (Finset.mem_of_mem_erase hm))).1 rfl)
        (by simp)
        ⟨r, fun hm => Finset.disjoint_left.1 hdXY hrX (Finset.mem_of_mem_erase hm),
          fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw; rcases hr_uw with rfl | rfl <;> [exact huK (h ▸ haK); exact hwK (h ▸ haK)],
          hrs⟩
        (fun x hx y hxy => by
          have hxF := Finset.mem_of_mem_erase (hunXY ▸ Finset.mem_union_right X (Finset.mem_of_mem_erase hx))
          have hxK : x ∈ K := by
            simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
            rcases hxF with h | rfl | rfl
            · exact h
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw hs_uw
              rcases hr_uw with h1 | h1 <;> rcases hs_uw with h2 | h2 <;> first
                | exact (hrs (h1.trans h2.symm)).elim
                | exact ((Finset.mem_erase.1 hx).1 h2.symm).elim
                | exact (Finset.disjoint_left.1 hdXY (h1 ▸ hrX) (Finset.mem_of_mem_erase hx)).elim
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw hs_uw
              rcases hr_uw with h1 | h1 <;> rcases hs_uw with h2 | h2 <;> first
                | exact (hrs (h1.trans h2.symm)).elim
                | exact ((Finset.mem_erase.1 hx).1 h2.symm).elim
                | exact (Finset.disjoint_left.1 hdXY (h1 ▸ hrX) (Finset.mem_of_mem_erase hx)).elim
          have hxa : x ≠ v := (Finset.mem_erase.1 (hunXY ▸ Finset.mem_union_right X (Finset.mem_of_mem_erase hx))).1
          rcases hbound x hxK y hxy with hK | hyu | hyw | ⟨hx_eq, _⟩
          · by_cases hya : y = v; · exact Or.inr (Or.inl hya)
            have hyY : y ∈ Y := (Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨hya, Finset.mem_union_left _ hK⟩)).resolve_left fun hX => by
              rw [hXr, Finset.mem_singleton] at hX
              simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw
              rcases hr_uw with rfl | rfl <;> [exact huK (hX ▸ hK); exact hwK (hX ▸ hK)]
            by_cases hys : y = s; · exact Or.inr (Or.inr hys)
            exact Or.inl (Finset.mem_erase.2 ⟨hys, hyY⟩)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw hs_uw
            rcases hr_uw with h1 | h1 <;> rcases hs_uw with h2 | h2 <;> first
              | exact Or.inr (Or.inr (hyu.trans h2.symm))
              | exact (hnoXY r hrX x (Finset.mem_of_mem_erase hx) (by rw [h1, ← hyu]; exact hxy.symm)).elim
              | exact (hrs (h1.trans h2.symm)).elim
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw hs_uw
            rcases hr_uw with h1 | h1 <;> rcases hs_uw with h2 | h2 <;> first
              | exact Or.inr (Or.inr (hyw.trans h2.symm))
              | exact (hnoXY r hrX x (Finset.mem_of_mem_erase hx) (by rw [h1, ← hyw]; exact hxy.symm)).elim
              | exact (hrs (h1.trans h2.symm)).elim
          · exact (hxa hx_eq).elim)
    exact ⟨v, hvK, hva, hnb⟩
  have hnb_u_exists : ∃ c ∈ K, G.Adj u c := by
    obtain ⟨r, _, hrS⟩ := hK_to_u haK
    cases hrev : r.reverse with
    | nil => exact (huK haK).elim
    | @cons _ c _ huc _ =>
      have hc : c ∈ K ∪ {u} := hrS c (by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp)
      simp only [Finset.mem_union, Finset.mem_singleton] at hc
      exact ⟨c, hc.resolve_right (G.ne_of_adj huc).symm, huc⟩
  have hnb_w_exists : ∃ c ∈ K, G.Adj w c := by
    obtain ⟨r, hrp, hrS⟩ := hK_to_w haK
    cases hrev : r.reverse with
    | nil => exact (hwK haK).elim
    | @cons _ c _ hwc _ =>
      have hc : c ∈ K ∪ {w} := hrS c (by rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp)
      simp only [Finset.mem_union, Finset.mem_singleton] at hc
      exact ⟨c, hc.resolve_right (G.ne_of_adj hwc).symm, hwc⟩
  have hsub_deg1 : ∀ {r s : V}, r ∈ ({u, w} : Finset V) → s ∈ ({u, w} : Finset V) → r ≠ s →
      r ∉ K → s ∉ K → r ≠ z → s ≠ z →
      (∃ c ∈ K, G.Adj r c) →
      (∃ d ∈ K, d ≠ a ∧ G.neighborFinset s ∩ K = {d}) →
      IsConnectedSet G ((K ∪ {r} : Finset V) : Set V) →
      IsTwoConnectedSet G (K ∪ {r}) ∨ ∃ c ∈ K, c ≠ a ∧ G.neighborFinset r ∩ K = {c} := by
    intro r s hr_uw hs_uw hrs hrK hsK hrz hsz hnb_r ⟨d, hdK, hda, hs_nb⟩ hconn_r
    by_cases h2 : IsTwoConnectedSet G (K ∪ {r})
    · exact Or.inl h2
    right
    have hcard3 : 3 ≤ (K ∪ {r}).card := by rw [Finset.card_union_of_disjoint (by simp [hrK]), Finset.card_singleton]; omega
    obtain ⟨v, hv, hdisc⟩ : ∃ v ∈ K ∪ {r}, ¬ IsConnectedSet G (((K ∪ {r}).erase v : Finset V) : Set V) := by
      by_contra hall; push Not at hall
      exact h2 ⟨hcard3, fun v hv => ⟨Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hv]; omega), (hall v hv).2⟩⟩
    obtain ⟨A, B, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, hun, hno⟩ := partition_of_not_isConnectedSet G ((K ∪ {r}).erase v)
      (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hv]; omega)) hdisc
    have hvA : v ∉ A := fun h => (Finset.mem_erase.1 (hun ▸ Finset.mem_union_left B h)).1 rfl
    have hvB : v ∉ B := fun h => (Finset.mem_erase.1 (hun ▸ Finset.mem_union_right A h)).1 rfl
    have hs_adj_imp : ∀ x ∈ K, G.Adj x s → x = d := fun x hxK hxs =>
      Finset.mem_singleton.1 (hs_nb ▸ Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G s x).2 hxs.symm, hxK⟩)
    have hbd_K : ∀ x ∈ K, ∀ y : V, G.Adj x y → y ∈ K ∨ y = r ∨ y = s ∨ (x = a ∧ y = z) := fun x hx y hxy => by
      rcases hbound x hx y hxy with h | hyu | hyw | h
      · exact Or.inl h
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw hs_uw
        rcases hr_uw with rfl | rfl <;> rcases hs_uw with rfl | rfl <;> tauto
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw hs_uw
        rcases hr_uw with rfl | rfl <;> rcases hs_uw with rfl | rfl <;> tauto
      · exact Or.inr (Or.inr (Or.inr h))
    by_cases hvr : v = r
    · subst hvr
      have hd_in : d ∈ A ∨ d ∈ B := Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨fun h => hrK (h ▸ hdK), Finset.mem_union_left _ hdK⟩)
      have hbad_side : ∀ {X Y : Finset V}, X ∪ Y = (K ∪ {v}).erase v → Disjoint X Y →
          (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) → X.Nonempty → d ∉ X → False := by
        intro X Y hunXY _ hnoXY hXne hdX
        have hXK : ∀ x ∈ X, x ∈ K := fun x hx => by
          have hm := Finset.mem_erase.1 (hunXY ▸ Finset.mem_union_left Y hx)
          exact (Finset.mem_union.1 hm.2).resolve_right (by simp [hm.1])
        exact hno_2cut v z X hrz hXne (fun h => (Finset.mem_erase.1 (hunXY ▸ Finset.mem_union_left Y h)).1 rfl)
          (fun h => hzK (hXK z h))
          ⟨s, fun h => hsK (hXK s h), hrs.symm, hsz⟩
          (fun x hx y hxy => by
            rcases hbd_K x (hXK x hx) y hxy with hK | hyv | hys | ⟨_, rfl⟩
            · rcases Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨fun h => hrK (by rw [← h]; exact hK), Finset.mem_union_left _ hK⟩) with hX | hY
              · exact Or.inl hX
              · exact (hnoXY x hx y hY hxy).elim
            · exact Or.inr (Or.inl hyv)
            · exact (hdX ((hs_adj_imp x (hXK x hx) (hys ▸ hxy)) ▸ hx)).elim
            · exact Or.inr (Or.inr rfl))
      rcases hd_in with hdA | hdB
      · exact (hbad_side (by rw [Finset.union_comm]; exact hun) hAB.symm (fun x hx y hy hxy => hno y hy x hx hxy.symm) ⟨b0, hb0⟩ (fun h => Finset.disjoint_left.1 hAB hdA h)).elim
      · exact (hbad_side hun hAB hno ⟨a0, ha0⟩ (fun h => Finset.disjoint_left.1 hAB h hdB)).elim
    have hvK : v ∈ K := (Finset.mem_union.1 hv).resolve_right (by simp [hvr])
    have hr_in : r ∈ A ∨ r ∈ B := Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨Ne.symm hvr, Finset.mem_union_right _ (by simp)⟩)
    have hkill_B : ∀ {X Y : Finset V}, X ∪ Y = (K ∪ {r}).erase v → Disjoint X Y →
        (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) → r ∈ X → Y.Nonempty →
        ∃ c ∈ K, c ≠ a ∧ G.neighborFinset r ∩ K = {c} := by
      intro X Y hunXY hdXY hnoXY hrX hYne
      have hYK : ∀ y ∈ Y, y ∈ K := fun y hy =>
        (Finset.mem_union.1 (Finset.mem_of_mem_erase (hunXY ▸ Finset.mem_union_right X hy))).resolve_right
          fun h => Finset.disjoint_left.1 hdXY (Finset.mem_singleton.1 h ▸ hrX) hy
      have hvy : v ∉ Y := fun h => (Finset.mem_erase.1 (hunXY ▸ Finset.mem_union_right X h)).1 rfl
      have hzv : v ≠ z := fun h => hzK (h ▸ hvK)
      have hv_ns : v ≠ s := fun h => hsK (h ▸ hvK)
      by_cases haY : a ∈ Y <;> by_cases hdY : d ∈ Y
      · -- Both `a, d ∈ Y` ⇒ `{v, r}` separates `X \ {r}` from `Y ∪ {s, z}`, forcing `X = {r}`!
        have hXr : X = {r} := by
          by_contra hne
          have hX_rem : (X.erase r).Nonempty := by
            by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
            exact hne (Finset.eq_singleton_iff_unique_mem.2 ⟨hrX, fun x hx => by
              by_contra hxr; exact Finset.notMem_empty x (hE ▸ Finset.mem_erase.2 ⟨hxr, hx⟩)⟩)
          exact hno_2cut v r (X.erase r) hvr hX_rem
            (fun hm => (Finset.mem_erase.1 (hunXY ▸ Finset.mem_union_left Y (Finset.mem_of_mem_erase hm))).1 rfl)
            (by simp)
            ⟨s, fun hm => hsK ((Finset.mem_union.1 (Finset.mem_of_mem_erase (hunXY ▸ Finset.mem_union_left Y (Finset.mem_of_mem_erase hm)))).resolve_right (by simp [(Finset.mem_erase.1 hm).1])),
              hv_ns.symm, hrs.symm⟩
            (fun x hx y hxy => by
              have hxF := Finset.mem_of_mem_erase (hunXY ▸ Finset.mem_union_left Y (Finset.mem_of_mem_erase hx))
              have hxK : x ∈ K := (Finset.mem_union.1 hxF).resolve_right (by simp [(Finset.mem_erase.1 hx).1])
              rcases hbd_K x hxK y hxy with hK | hyr' | hys' | ⟨hxa, _⟩
              · by_cases hyv : y = v; · exact Or.inr (Or.inl hyv)
                by_cases hyr : y = r; · exact Or.inr (Or.inr hyr)
                rcases Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_union_left _ hK⟩) with hX | hY
                · exact Or.inl (Finset.mem_erase.2 ⟨hyr, hX⟩)
                · exact (hnoXY x (Finset.mem_of_mem_erase hx) y hY hxy).elim
              · exact Or.inr (Or.inr hyr')
              · exact (Finset.disjoint_left.1 hdXY ((hs_adj_imp x hxK (hys' ▸ hxy)) ▸ Finset.mem_of_mem_erase hx) hdY).elim
              · exact (Finset.disjoint_left.1 hdXY (hxa ▸ Finset.mem_of_mem_erase hx) haY).elim)
        have hnb_rv : G.neighborFinset r ∩ K = {v} := by
          obtain ⟨c0, hc0K, hrc0⟩ := hnb_r
          have hc0v : c0 = v := by
            by_contra hne
            rcases Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨hne, Finset.mem_union_left _ hc0K⟩) with hX | hY
            · rw [hXr, Finset.mem_singleton] at hX; exact hrK (hX ▸ hc0K)
            · exact hnoXY r hrX c0 hY hrc0
          ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          exact ⟨fun ⟨hrx, hxK⟩ => by
            by_contra hxv
            rcases Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨hxv, Finset.mem_union_left _ hxK⟩) with hX | hY
            · rw [hXr, Finset.mem_singleton] at hX; exact hrK (hX ▸ hxK)
            · exact hnoXY r hrX x hY hrx, fun h => h ▸ ⟨hc0v ▸ hrc0, hvK⟩⟩
        exact ⟨v, hvK, fun h => (Finset.mem_erase.1 (hunXY ▸ Finset.mem_union_right X haY)).1 h.symm, hnb_rv⟩
      · exact (hno_2cut v z Y hzv hYne hvy (fun h => hzK (hYK z h)) ⟨r, fun h => hrK (hYK r h), Ne.symm hvr, hrz⟩
          (fun y hy t hyt => by
            rcases hbd_K y (hYK y hy) t hyt with hK | htr | hts | ⟨_, rfl⟩
            · by_cases htv : t = v; · exact Or.inr (Or.inl htv)
              rcases Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨htv, Finset.mem_union_left _ hK⟩) with hX | hY
              · exact (hnoXY t hX y hy hyt.symm).elim
              · exact Or.inl hY
            · exact (hnoXY r hrX y hy (htr ▸ hyt.symm)).elim
            · exact (hdY ((hs_adj_imp y (hYK y hy) (hts ▸ hyt)) ▸ hy)).elim
            · exact Or.inr (Or.inr rfl))).elim
      · exact (hno_2cut v s Y hv_ns hYne hvy (fun h => hsK (hYK s h)) ⟨r, fun h => hrK (hYK r h), Ne.symm hvr, hrs⟩
          (fun y hy t hyt => by
            rcases hbd_K y (hYK y hy) t hyt with hK | htr | hts | ⟨rfl, _⟩
            · by_cases htv : t = v; · exact Or.inr (Or.inl htv)
              rcases Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨htv, Finset.mem_union_left _ hK⟩) with hX | hY
              · exact (hnoXY t hX y hy hyt.symm).elim
              · exact Or.inl hY
            · exact (hnoXY r hrX y hy (htr ▸ hyt.symm)).elim
            · exact Or.inr (Or.inr hts)
            · exact (haY hy).elim)).elim
      · exact (hno_2cut v r Y hvr hYne hvy (fun h => hrK (hYK r h)) ⟨z, fun h => hzK (hYK z h), hzv.symm, hrz.symm⟩
          (fun y hy t hyt => by
            rcases hbd_K y (hYK y hy) t hyt with hK | htr | hts | ⟨rfl, _⟩
            · by_cases htv : t = v; · exact Or.inr (Or.inl htv)
              rcases Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨htv, Finset.mem_union_left _ hK⟩) with hX | hY
              · exact (hnoXY t hX y hy hyt.symm).elim
              · exact Or.inl hY
            · exact Or.inr (Or.inr htr)
            · exact (hdY ((hs_adj_imp y (hYK y hy) (hts ▸ hyt)) ▸ hy)).elim
            · exact (haY hy).elim)).elim
    rcases hr_in with hrA | hrB
    · exact hkill_B hun hAB hno hrA ⟨b0, hb0⟩
    · exact hkill_B (by rw [Finset.union_comm]; exact hun) hAB.symm (fun x hx y hy hxy => hno y hy x hx hxy.symm) hrB ⟨a0, ha0⟩
  -- Main step: check `IsTwoConnectedSet G F`!
  by_cases h2F : IsTwoConnectedSet G F
  · exact Or.inl h2F
  have hF3 : 3 ≤ F.card := by
    have : F.card = K.card + 2 := by rw [Finset.card_union_of_disjoint (by simp [huK, hwK]), Finset.card_pair huw]
    omega
  obtain ⟨v, hvF, hdisc⟩ : ∃ v ∈ F, ¬ IsConnectedSet G ((F.erase v : Finset V) : Set V) := by
    by_contra hall; push Not at hall
    exact h2F ⟨hF3, fun v hv => ⟨Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hv]; omega), (hall v hv).2⟩⟩
  obtain ⟨A, B, ⟨a0, ha0⟩, ⟨b0, hb0⟩, hAB, hun, hno⟩ := partition_of_not_isConnectedSet G (F.erase v)
    (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hvF]; omega)) hdisc
  have hside_pure : ∀ {r s : V} {X Y : Finset V}, r = v → r ∈ ({u, w} : Finset V) → s ∈ ({u, w} : Finset V) → s ≠ r →
      X ∪ Y = F.erase v → Disjoint X Y → (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) →
      s ∉ X → X.Nonempty → False := by
    intro r s X Y hrv hr_uw hs_uw hsr hunXY _ hnoXY hsX hXne
    have hXK : ∀ x ∈ X, x ∈ K := fun x hx => by
      have hm := hunXY ▸ Finset.mem_union_left Y hx
      have hxF := Finset.mem_of_mem_erase hm
      simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw hs_uw
      rcases hxF with h | rfl | rfl
      · exact h
      · rcases hr_uw with rfl | rfl <;> rcases hs_uw with rfl | rfl <;> first
          | exact (hsr rfl).elim | exact (hsX hx).elim | exact ((Finset.mem_erase.1 hm).1 hrv).elim
      · rcases hr_uw with rfl | rfl <;> rcases hs_uw with rfl | rfl <;> first
          | exact (hsr rfl).elim | exact (hsX hx).elim | exact ((Finset.mem_erase.1 hm).1 hrv).elim
    have hvz : v ≠ z := by
      simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvF
      rcases hvF with h | rfl | rfl <;> [exact fun e => hzK (e ▸ h); exact huz; exact hwz]
    have hsz : s ≠ z := by simp only [Finset.mem_insert, Finset.mem_singleton] at hs_uw; rcases hs_uw with rfl | rfl <;> [exact huz; exact hwz]
    exact hno_2cut v z X hvz hXne (fun h => (Finset.mem_erase.1 (hunXY ▸ Finset.mem_union_left Y h)).1 rfl)
      (fun h => hzK (hXK z h)) ⟨s, hsX, hrv ▸ hsr, hsz⟩
      (fun x hx y hxy => by
        rcases hbound x (hXK x hx) y hxy with hK | hyu | hyw | ⟨_, rfl⟩
        · by_cases hyv : y = v; · exact Or.inr (Or.inl hyv)
          rcases Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_union_left _ hK⟩) with hX | hY
          · exact Or.inl hX
          · exact (hnoXY x hx y hY hxy).elim
        · by_cases huv : u = v; · exact Or.inr (Or.inl (hyu.trans huv))
          have huY : u ∈ Y := (Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨huv, show u ∈ F from Finset.mem_union_right K (Finset.mem_insert_self u {w})⟩)).resolve_left fun h => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs_uw
            rcases hs_uw with hsu | hsw <;> [exact hsX (hsu ▸ h); exact huK (hXK u h)]
          exact (hnoXY x hx u huY (hyu ▸ hxy)).elim
        · by_cases hwv : w = v; · exact Or.inr (Or.inl (hyw.trans hwv))
          have hwY : w ∈ Y := (Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨hwv, show w ∈ F from Finset.mem_union_right K (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))⟩)).resolve_left fun h => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs_uw
            rcases hs_uw with hsu | hsw <;> [exact hwK (hXK w h); exact hsX (hsw ▸ h)]
          exact (hnoXY x hx w hwY (hyw ▸ hxy)).elim
        · exact Or.inr (Or.inr rfl))
  by_cases hvu : v = u
  · have hw_in : w ∈ A ∨ w ∈ B := Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hvu ▸ huw.symm, Finset.mem_union_right _ (by simp)⟩)
    rcases hw_in with hwA | hwB
    · exact (hside_pure hvu.symm (by simp) (by simp) (hvu ▸ huw.symm) (by rw [Finset.union_comm]; exact hun) hAB.symm (fun x hx y hy hxy => hno y hy x hx hxy.symm) (fun h => Finset.disjoint_left.1 hAB hwA h) ⟨b0, hb0⟩).elim
    · exact (hside_pure hvu.symm (by simp) (by simp) (hvu ▸ huw.symm) hun hAB hno (fun h => Finset.disjoint_left.1 hAB h hwB) ⟨a0, ha0⟩).elim
  by_cases hvw : v = w
  · have hu_in : u ∈ A ∨ u ∈ B := Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨hvw ▸ huw, Finset.mem_union_right _ (by simp)⟩)
    rcases hu_in with huA | huB
    · exact (hside_pure hvw.symm (by simp) (by simp) (hvw ▸ huw) (by rw [Finset.union_comm]; exact hun) hAB.symm (fun x hx y hy hxy => hno y hy x hx hxy.symm) (fun h => Finset.disjoint_left.1 hAB huA h) ⟨b0, hb0⟩).elim
    · exact (hside_pure hvw.symm (by simp) (by simp) (hvw ▸ huw) hun hAB hno (fun h => Finset.disjoint_left.1 hAB h huB) ⟨a0, ha0⟩).elim
  have hvK : v ∈ K := by
    simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvF
    rcases hvF with h | h | h <;> [exact h; exact (hvu h).elim; exact (hvw h).elim]
  have hu_in : u ∈ A ∨ u ∈ B := Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨Ne.symm hvu, Finset.mem_union_right _ (by simp)⟩)
  have hw_in : w ∈ A ∨ w ∈ B := Finset.mem_union.1 (hun ▸ Finset.mem_erase.2 ⟨Ne.symm hvw, Finset.mem_union_right _ (by simp)⟩)
  have hsame : ∀ {X Y : Finset V}, X ∪ Y = F.erase v → Disjoint X Y →
      (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) → u ∈ X → w ∈ X → Y.Nonempty → False := by
    intro X Y hunXY hdXY hnoXY huX hwX hYne
    have hYK : ∀ y ∈ Y, y ∈ K := fun y hy => by
      have hm := Finset.mem_of_mem_erase (hunXY ▸ Finset.mem_union_right X hy)
      simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | rfl | rfl <;> [exact h; exact (Finset.disjoint_left.1 hdXY huX hy).elim; exact (Finset.disjoint_left.1 hdXY hwX hy).elim]
    exact hno_2cut v z Y (fun h => hzK (h ▸ hvK)) hYne
      (fun h => (Finset.mem_erase.1 (hunXY ▸ Finset.mem_union_right X h)).1 rfl)
      (fun h => hzK (hYK z h)) ⟨u, fun h => huK (hYK u h), Ne.symm hvu, huz⟩
      (fun y hy t hyt => by
        rcases hbound y (hYK y hy) t hyt with hK | htu | htw | ⟨_, rfl⟩
        · by_cases htv : t = v; · exact Or.inr (Or.inl htv)
          rcases Finset.mem_union.1 (hunXY ▸ Finset.mem_erase.2 ⟨htv, Finset.mem_union_left _ hK⟩) with hX | hY
          · exact (hnoXY t hX y hy hyt.symm).elim
          · exact Or.inl hY
        · exact (hnoXY u huX y hy (htu ▸ hyt.symm)).elim
        · exact (hnoXY w hwX y hy (htw ▸ hyt.symm)).elim
        · exact Or.inr (Or.inr rfl))
  have hsplit_case : ∀ {X Y : Finset V}, X ∪ Y = F.erase v → Disjoint X Y →
      (∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) → u ∈ X → w ∈ Y →
      (∃ c ∈ K, c ≠ a ∧ G.neighborFinset w ∩ K = {c} ∧
        (IsTwoConnectedSet G (K ∪ {u}) ∨ ∃ d ∈ K, d ≠ a ∧ G.neighborFinset u ∩ K = {d})) ∨
      (∃ d ∈ K, d ≠ a ∧ G.neighborFinset u ∩ K = {d} ∧ IsTwoConnectedSet G (K ∪ {w})) := by
    intro X Y hunXY hdXY hnoXY huX hwY
    have huniq_XY : X = {u} ∨ Y = {w} := by
      by_contra hboth; push Not at hboth
      have hX_rem : (X.erase u).Nonempty := by
        by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
        exact hboth.1 (Finset.eq_singleton_iff_unique_mem.2 ⟨huX, fun x hx => by
          by_contra hxu; exact Finset.notMem_empty x (hE ▸ Finset.mem_erase.2 ⟨hxu, hx⟩)⟩)
      have hY_rem : (Y.erase w).Nonempty := by
        by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
        exact hboth.2 (Finset.eq_singleton_iff_unique_mem.2 ⟨hwY, fun x hx => by
          by_contra hxw; exact Finset.notMem_empty x (hE ▸ Finset.mem_erase.2 ⟨hxw, hx⟩)⟩)
      have hside : ∀ {Z W' : Finset V} {r s : V}, Z ∪ W' = F.erase v → Disjoint Z W' →
          (∀ x ∈ Z, ∀ y ∈ W', ¬ G.Adj x y) → r ∈ Z → s ∈ W' →
          r ∈ ({u, w} : Finset V) → s ∈ ({u, w} : Finset V) → r ≠ s →
          r ∉ K → s ∉ K → r ≠ z → s ≠ z →
          (Z.erase r).Nonempty → a ∉ Z → False := by
        intro Z W' r s hunZW hdZW hnoZW hrZ hsW' hr_uw hs_uw hrs hrK hsK hrz _ hZ_rem haZ
        have hZK : ∀ x ∈ Z.erase r, x ∈ K := fun x hx => by
          have hm := Finset.mem_of_mem_erase (hunZW ▸ Finset.mem_union_left W' (Finset.mem_of_mem_erase hx))
          simp only [F, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw hs_uw
          rcases hm with h | rfl | rfl
          · exact h
          · rcases hr_uw with rfl | rfl <;> rcases hs_uw with rfl | rfl <;> first
              | exact (hrs rfl).elim | exact ((Finset.mem_erase.1 hx).1 rfl).elim | exact (Finset.disjoint_left.1 hdZW (Finset.mem_of_mem_erase hx) hsW').elim
          · rcases hr_uw with rfl | rfl <;> rcases hs_uw with rfl | rfl <;> first
              | exact (hrs rfl).elim | exact ((Finset.mem_erase.1 hx).1 rfl).elim | exact (Finset.disjoint_left.1 hdZW (Finset.mem_of_mem_erase hx) hsW').elim
        have hr_nv : r ≠ v := (Finset.mem_erase.1 (hunZW ▸ Finset.mem_union_left W' hrZ)).1
        exact hno_2cut v r (Z.erase r) hr_nv.symm hZ_rem
          (fun h => (Finset.mem_erase.1 (hunZW ▸ Finset.mem_union_left W' (Finset.mem_of_mem_erase h))).1 rfl)
          (by simp)
          ⟨z, fun h => hzK (hZK z h), fun h => hzK (h ▸ hvK), hrz.symm⟩
          (fun x hx y hxy => by
            rcases hbound x (hZK x hx) y hxy with hK | rfl | rfl | ⟨rfl, _⟩
            · by_cases hyv : y = v; · exact Or.inr (Or.inl hyv)
              by_cases hyr : y = r; · exact Or.inr (Or.inr hyr)
              rcases Finset.mem_union.1 (hunZW ▸ Finset.mem_erase.2 ⟨hyv, Finset.mem_union_left _ hK⟩) with hZ | hW'
              · exact Or.inl (Finset.mem_erase.2 ⟨hyr, hZ⟩)
              · exact (hnoZW x (Finset.mem_of_mem_erase hx) y hW' hxy).elim
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw hs_uw
              rcases hr_uw with h1 | h1 <;> rcases hs_uw with h2 | h2
              · exact (hrs (h1.trans h2.symm)).elim
              · exact Or.inr (Or.inr h1.symm)
              · exact (hnoZW x (Finset.mem_of_mem_erase hx) s hsW' (h2 ▸ hxy)).elim
              · exact (hrs (h1.trans h2.symm)).elim
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hr_uw hs_uw
              rcases hr_uw with h1 | h1 <;> rcases hs_uw with h2 | h2
              · exact (hrs (h1.trans h2.symm)).elim
              · exact (hnoZW x (Finset.mem_of_mem_erase hx) s hsW' (h2 ▸ hxy)).elim
              · exact Or.inr (Or.inr h1.symm)
              · exact (hrs (h1.trans h2.symm)).elim
            · exact (haZ (Finset.mem_of_mem_erase hx)).elim)
      by_cases haX : a ∈ X
      · exact hside (by rw [Finset.union_comm]; exact hunXY) hdXY.symm (fun x hx y hy hxy => hnoXY y hy x hx hxy.symm)
          hwY huX (by simp) (by simp) huw.symm hwK huK hwz huz hY_rem (fun h => Finset.disjoint_left.1 hdXY haX h)
      · exact hside hunXY hdXY hnoXY huX hwY (by simp) (by simp) huw huK hwK huz hwz hX_rem haX
    rcases huniq_XY with hXu | hYw
    · have hd := huniq_step (by simp) (by simp) huw hnb_u_exists hvK hunXY hdXY hnoXY huX hwY hXu
      rcases hsub_deg1 (by simp) (by simp) huw.symm hwK huK hwz huz hnb_w_exists hd hconn_Kw with h2w | hc
      · exact Or.inr (by obtain ⟨d0, hd0K, hd0a, hd0nb⟩ := hd; exact ⟨d0, hd0K, hd0a, hd0nb, h2w⟩)
      · obtain ⟨c0, hc0K, hc0a, hc0nb⟩ := hc
        exact Or.inl ⟨c0, hc0K, hc0a, hc0nb, Or.inr hd⟩
    · have hc := huniq_step (by simp) (by simp) huw.symm hnb_w_exists hvK (by rw [Finset.union_comm]; exact hunXY) hdXY.symm
        (fun x hx y hy hxy => hnoXY y hy x hx hxy.symm) hwY huX hYw
      rcases hsub_deg1 (by simp) (by simp) huw huK hwK huz hwz hnb_u_exists hc hconn_Ku with h2u | hd
      · obtain ⟨c0, hc0K, hc0a, hc0nb⟩ := hc
        exact Or.inl ⟨c0, hc0K, hc0a, hc0nb, Or.inl h2u⟩
      · obtain ⟨c0, hc0K, hc0a, hc0nb⟩ := hc
        exact Or.inl ⟨c0, hc0K, hc0a, hc0nb, Or.inr hd⟩
  rcases hu_in with huA | huB <;> rcases hw_in with hwA | hwB
  · exact (hsame hun hAB hno huA hwA ⟨b0, hb0⟩).elim
  · exact Or.inr (hsplit_case hun hAB hno huA hwB)
  · exact Or.inr (hsplit_case (by rw [Finset.union_comm]; exact hun) hAB.symm (fun x hx y hy hxy => hno y hy x hx hxy.symm) huB hwA)
  · exact (hsame (by rw [Finset.union_comm]; exact hun) hAB.symm (fun x hx y hy hxy => hno y hy x hx hxy.symm) huB hwB ⟨a0, ha0⟩).elim

/-- If a branch `F = K ∪ {u, w}` (`2 ≤ |K|`, `¬ G.Adj u w`) has `w` with unique neighbor `c ∈ K`
and `u` with unique neighbor `d ∈ K`, then `e(K) = e(F) - 2`! -/
lemma card_edgesIn_K_of_two_deg_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V} {u w c d : V}
    (huw : u ≠ w) (huK : u ∉ K) (hwK : w ∉ K) (hcK : c ∈ K) (hdK : d ∈ K)
    (hnsuw : ¬ G.Adj u w)
    (hw_nb : G.neighborFinset w ∩ K = {c}) (hu_nb : G.neighborFinset u ∩ K = {d}) :
    (edgesIn G (K ∪ {u, w})).card = (edgesIn G K).card + 2 := by
  have heq : edgesIn G (K ∪ {u, w}) = insert s(w, c) (insert s(u, d) (edgesIn G K)) := by
    ext e; simp only [Finset.mem_insert, mem_edgesIn]
    induction e using Sym2.ind with | _ x y =>
    constructor
    · rintro ⟨hxy, hsub⟩
      have hx := hsub x (by simp); have hy := hsub y (by simp)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hxy' : G.Adj x y := G.mem_edgeSet.1 hxy
      rcases hx with hxK | hxu | hxw <;> rcases hy with hyK | hyu | hyw
      · exact Or.inr (Or.inr ⟨hxy, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> assumption⟩)
      · have hxd : x = d := Finset.mem_singleton.1 (by rw [← hu_nb]; exact Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G u x).2 (by rw [← hyu]; exact hxy'.symm), hxK⟩)
        exact Or.inr (Or.inl (by rw [hxd, hyu, Sym2.eq_swap]))
      · have hxc : x = c := Finset.mem_singleton.1 (by rw [← hw_nb]; exact Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G w x).2 (by rw [← hyw]; exact hxy'.symm), hxK⟩)
        exact Or.inl (by rw [hxc, hyw, Sym2.eq_swap])
      · have hyd : y = d := Finset.mem_singleton.1 (by rw [← hu_nb]; exact Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G u y).2 (by rw [← hxu]; exact hxy'), hyK⟩)
        exact Or.inr (Or.inl (by rw [hxu, hyd]))
      · exact (G.loopless.irrefl _ (by rw [hxu, hyu] at hxy'; exact hxy')).elim
      · exact (hnsuw (by rw [hxu, hyw] at hxy'; exact hxy')).elim
      · have hyc : y = c := Finset.mem_singleton.1 (by rw [← hw_nb]; exact Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G w y).2 (by rw [← hxw]; exact hxy'), hyK⟩)
        exact Or.inl (by rw [hxw, hyc])
      · exact (hnsuw (by rw [hxw, hyu] at hxy'; exact hxy'.symm)).elim
      · exact (G.loopless.irrefl _ (by rw [hxw, hyw] at hxy'; exact hxy')).elim
    · rintro (he | he | ⟨hxy, hsub⟩)
      · have hwc : G.Adj w c := (SimpleGraph.mem_neighborFinset G w c).1 (Finset.mem_inter.1 (by rw [hw_nb]; simp)).1
        rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hwc, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> simp [hcK]⟩
        · exact ⟨hwc.symm, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> simp [hcK]⟩
      · have hud : G.Adj u d := (SimpleGraph.mem_neighborFinset G u d).1 (Finset.mem_inter.1 (by rw [hu_nb]; simp)).1
        rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hud, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> simp [hdK]⟩
        · exact ⟨hud.symm, fun t ht => by rw [Sym2.mem_iff] at ht; rcases ht with rfl | rfl <;> simp [hdK]⟩
      · exact ⟨hxy, fun t ht => Finset.mem_union_left _ (hsub t ht)⟩
  have h1 : s(w, c) ≠ s(u, d) := fun h => by
    rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huw h1.symm
    · exact hwK (h1 ▸ hdK)
  have h2 : s(u, d) ∉ edgesIn G K := fun h => huK ((mem_edgesIn G K _).1 h |>.2 u (by simp))
  have h3' : s(w, c) ∉ edgesIn G K := fun h => hwK ((mem_edgesIn G K _).1 h |>.2 w (by simp))
  rw [heq, Finset.card_insert_of_notMem (by simp [h1, h3']), Finset.card_insert_of_notMem h2]

/-! ### Subcase A: `¬ IsGoodVertex G z` (Types I, III, II) -/

set_option maxHeartbeats 1600000 in
/-- Type I (`B₁ = {u}, B₂ = {w}`): proves `5 ≤ (goodSet G).card` for `e ∈ {2n - 2, 2n - 1}`! -/
lemma subcase_type1 {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n : ℕ} (ih : IndHypFull n)
    (h3 : IsThreeConnected G) (hlt : Fintype.card V ≤ n)
    (he : G.edgeFinset.card = 2 * Fintype.card V - 2 ∨ G.edgeFinset.card = 2 * Fintype.card V - 1)
    {z a₁ a₂ a₃ : V} (hz_n : G.neighborFinset z = {a₁, a₂, a₃})
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (W : WMDecompG G z a₁ a₂ a₃) (hB1 : W.B₁.card = 1) (hB2 : W.B₂.card = 1) :
    5 ≤ (goodSet G).card := by
  have haz1 : G.Adj a₁ z := ((SimpleGraph.mem_neighborFinset G z a₁).1 (hz_n.symm ▸ by simp)).symm
  have haz2 : G.Adj a₂ z := ((SimpleGraph.mem_neighborFinset G z a₂).1 (hz_n.symm ▸ by simp)).symm
  have haz3 : G.Adj a₃ z := ((SimpleGraph.mem_neighborFinset G z a₃).1 (hz_n.symm ▸ by simp)).symm
  -- Build reusable branch-1 queries on ANY rotation `R` of `W`!
  have hbranch_d0_s1 : ∀ {b₁ b₂ b₃ : V} (R : WMDecompG G z b₁ b₂ b₃),
      G.neighborFinset z = {b₁, b₂, b₃} → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      R.B₁.card = 1 → R.B₂.card = 1 → G.Adj R.u₁ R.w₁ →
      (edgesIn G (R.K₁ ∪ {R.u₁, R.w₁})).card = 2 * R.K₁.card + 1 →
      4 ≤ (goodSet G ∩ (R.K₁ ∪ {R.u₁, R.w₁})).card ∨ 1 ≤ (goodSet G ∩ R.K₁).card := by
    intro b₁ b₂ b₃ R hzn h12' h13' h23' hb1 hb2 hsuw hf1
    obtain ⟨_, _, huw, hu12, hu23, hw12, hw23, hcv, _⟩ := branch_edge_count_type1 h3 R hzn h12' h13' h23' hb1 hb2
    have hbz1 : G.Adj b₁ z := ((SimpleGraph.mem_neighborFinset G z b₁).1 (hzn.symm ▸ by simp)).symm
    have hbz2 : G.Adj b₂ z := ((SimpleGraph.mem_neighborFinset G z b₂).1 (hzn.symm ▸ by simp)).symm
    have hbz3 : G.Adj b₃ z := ((SimpleGraph.mem_neighborFinset G z b₃).1 (hzn.symm ▸ by simp)).symm
    have huK₁ : R.u₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₁
    have hwK₁ : R.w₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₂ h R.hw₁
    have huK₂ : R.u₁ ∉ R.K₂ := fun h => Finset.disjoint_left.1 R.hK₂B₁ h R.hu₁
    have hwK₂ : R.w₁ ∉ R.K₂ := fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₁
    have huK₃ : R.u₁ ∉ R.K₃ := fun h => Finset.disjoint_left.1 R.hK₃B₁ h R.hu₁
    have hwK₃ : R.w₁ ∉ R.K₃ := fun h => Finset.disjoint_left.1 R.hK₃B₂ h R.hw₁
    have huz : R.u₁ ≠ z := (not_mem_of_eq_mem R.hzB₁ R.hu₁).symm
    have hwz : R.w₁ ≠ z := (not_mem_of_eq_mem R.hzB₂ R.hw₁).symm
    obtain ⟨q2, hq2p, hq2in⟩ := takeUntil_a_in (hw12 ▸ hwK₂) R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
    obtain ⟨q3, hq3p, hq3in⟩ := dropUntil_a_rev_in (hu12.trans hu23 ▸ huK₃) R.hK₃_a R.hp₃_path R.ha₃_p₃ R.hp₃_in
    let q2' : G.Walk R.u₁ b₂ := q2.copy hu12.symm rfl
    let q3' : G.Walk R.w₁ b₃ := q3.copy (hw12.trans hw23).symm rfl
    have hq2'p : q2'.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq2p.support_nodup
    have hq3'p : q3'.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq3p.support_nodup
    have hq2'i : ∀ x ∈ q2'.support, x = R.u₁ ∨ x ∈ R.K₂ := fun x hx => by
      rw [Walk.support_copy] at hx; rcases hq2in x hx with h | h <;> [exact Or.inl (hu12 ▸ h); exact Or.inr h]
    have hq3'i : ∀ x ∈ q3'.support, x = R.w₁ ∨ x ∈ R.K₃ := fun x hx => by
      rw [Walk.support_copy] at hx; rcases hq3in x hx with h | h <;> [exact Or.inl ((hw12.trans hw23) ▸ h); exact Or.inr h]
    let r_ua : G.Walk R.u₁ b₁ := q2'.append (.cons hbz2 (.cons hbz1.symm .nil))
    let r_wa : G.Walk R.w₁ b₁ := q3'.append (.cons hbz3 (.cons hbz1.symm .nil))
    let r_uw : G.Walk R.u₁ R.w₁ := q2'.append (.cons hbz2 (.cons hbz3.symm q3'.reverse))
    have hb2z_p : (Walk.cons hbz2 (Walk.cons hbz1.symm Walk.nil) : G.Walk b₂ b₁).IsPath := by
      rw [Walk.isPath_def]; simp [G.ne_of_adj hbz2, G.ne_of_adj hbz1.symm, h12'.symm]
    have hb3z_p : (Walk.cons hbz3 (Walk.cons hbz1.symm Walk.nil) : G.Walk b₃ b₁).IsPath := by
      rw [Walk.isPath_def]; simp [G.ne_of_adj hbz3, G.ne_of_adj hbz1.symm, h13'.symm]
    have hrua : r_ua.IsPath := isPath_append_of_inter hq2'p hb2z_p fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hq2'i x hx1 with hxu | hK2 <;> rcases hx2 with hxb | hxz | hxb1
      · exact (huK₂ (mem_of_eq_mem (hxu.symm.trans hxb) R.hK₂_a)).elim
      · exact (huz (hxu.symm.trans hxz)).elim
      · exact (huK₁ (mem_of_eq_mem (hxu.symm.trans hxb1) R.hK₁_a)).elim
      · exact hxb
      · exact (R.hzK₂ (mem_of_eq_mem hxz.symm hK2)).elim
      · exact (Finset.disjoint_left.1 R.hK12 (mem_of_eq_mem hxb1 R.hK₁_a) hK2).elim
    have hrwa : r_wa.IsPath := isPath_append_of_inter hq3'p hb3z_p fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hq3'i x hx1 with hxw | hK3 <;> rcases hx2 with hxb | hxz | hxb1
      · exact (hwK₃ (mem_of_eq_mem (hxw.symm.trans hxb) R.hK₃_a)).elim
      · exact (hwz (hxw.symm.trans hxz)).elim
      · exact (hwK₁ (mem_of_eq_mem (hxw.symm.trans hxb1) R.hK₁_a)).elim
      · exact hxb
      · exact (R.hzK₃ (mem_of_eq_mem hxz.symm hK3)).elim
      · exact (Finset.disjoint_left.1 R.hK13 (mem_of_eq_mem hxb1 R.hK₁_a) hK3).elim
    have hmid_p : (Walk.cons hbz2 (Walk.cons hbz3.symm q3'.reverse) : G.Walk b₂ R.w₁).IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, by rw [Walk.support_reverse]; exact List.nodup_reverse.2 hq3'p.support_nodup⟩
      · simp only [List.mem_cons, Walk.support_reverse, List.mem_reverse, not_or]
        exact ⟨G.ne_of_adj hbz2, fun hm => by
          rcases hq3'i b₂ hm with h | h <;> [exact hwK₂ (mem_of_eq_mem h.symm R.hK₂_a); exact Finset.disjoint_left.1 R.hK23 R.hK₂_a h]⟩
      · rw [Walk.support_reverse, List.mem_reverse]; intro hm
        rcases hq3'i z hm with h | h <;> [exact hwz h.symm; exact R.hzK₃ h]
    have hruw : r_uw.IsPath := isPath_append_of_inter hq2'p hmid_p fun x hx1 hx2 => by
      simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx2
      rcases hq2'i x hx1 with hxu | hK2 <;> rcases hx2 with hxb | hxz | h3'
      · exact (huK₂ (mem_of_eq_mem (hxu.symm.trans hxb) R.hK₂_a)).elim
      · exact (huz (hxu.symm.trans hxz)).elim
      · rcases hq3'i x h3' with hxw | hK3
        · exact (huw (hxu.symm.trans hxw)).elim
        · exact (huK₃ (mem_of_eq_mem hxu.symm hK3)).elim
      · exact hxb
      · exact (R.hzK₂ (mem_of_eq_mem hxz.symm hK2)).elim
      · rcases hq3'i x h3' with hxw | hK3
        · exact (hwK₂ (mem_of_eq_mem hxw.symm hK2)).elim
        · exact (Finset.disjoint_left.1 R.hK23 hK2 hK3).elim
    have hlt_K : R.K₁.card + 3 < n := by
      have : 1 ≤ R.K₂.card := Finset.card_pos.2 ⟨b₂, R.hK₂_a⟩
      have : 1 ≤ R.K₃.card := Finset.card_pos.2 ⟨b₃, R.hK₃_a⟩
      omega
    exact branch_good_ge_one_d0 ih.1 h3 huw huz hwz huK₁ hwK₁ R.hzK₁ R.hK₁_a hbz1 hlt_K
      R.hbound₁ hf1 r_uw hruw
      (fun x hx hxS => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases (mem_support_append_iff q2' _ x).1 hx with h1 | h2
        · rcases hq2'i x h1 with rfl | hK2
          · exact Or.inl rfl
          · rcases hxS with h | h | h
            · exact (Finset.disjoint_left.1 R.hK12 h hK2).elim
            · exact (huK₂ (h ▸ hK2)).elim
            · exact (hwK₂ (h ▸ hK2)).elim
        · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2
          rcases h2 with rfl | rfl | h3'
          · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK12 h R.hK₂_a).elim; exact (huK₂ (h ▸ R.hK₂_a)).elim; exact (hwK₂ (h ▸ R.hK₂_a)).elim]
          · rcases hxS with h | h | h <;> [exact (R.hzK₁ h).elim; exact (huz h.symm).elim; exact (hwz h.symm).elim]
          · rcases hq3'i x h3' with rfl | hK3
            · exact Or.inr rfl
            · rcases hxS with h | h | h
              · exact (Finset.disjoint_left.1 R.hK13 h hK3).elim
              · exact (huK₃ (h ▸ hK3)).elim
              · exact (hwK₃ (h ▸ hK3)).elim)
      ((mem_support_append_iff q2' _ z).2 (Or.inr (by simp)))
      r_ua hrua
      (fun x hx hxS => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases (mem_support_append_iff q2' _ x).1 hx with h1 | h2
        · rcases hq2'i x h1 with rfl | hK2
          · exact Or.inl rfl
          · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK12 h hK2).elim; exact (huK₂ (h ▸ hK2)).elim; exact (hwK₂ (h ▸ hK2)).elim]
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl
          · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK12 h R.hK₂_a).elim; exact (huK₂ (h ▸ R.hK₂_a)).elim; exact (hwK₂ (h ▸ R.hK₂_a)).elim]
          · rcases hxS with h | h | h <;> [exact (R.hzK₁ h).elim; exact (huz h.symm).elim; exact (hwz h.symm).elim]
          · exact Or.inr rfl)
      (two_le_length_of_mem_interior r_ua ((mem_support_append_iff q2' _ z).2 (Or.inr (by simp))) huz.symm (fun h => R.hzK₁ (h ▸ R.hK₁_a)))
      r_wa hrwa
      (fun x hx hxS => by
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases (mem_support_append_iff q3' _ x).1 hx with h1 | h2
        · rcases hq3'i x h1 with rfl | hK3
          · exact Or.inl rfl
          · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK13 h hK3).elim; exact (huK₃ (h ▸ hK3)).elim; exact (hwK₃ (h ▸ hK3)).elim]
        · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with rfl | rfl | rfl
          · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK13 h R.hK₃_a).elim; exact (huK₃ (h ▸ R.hK₃_a)).elim; exact (hwK₃ (h ▸ R.hK₃_a)).elim]
          · rcases hxS with h | h | h <;> [exact (R.hzK₁ h).elim; exact (huz h.symm).elim; exact (hwz h.symm).elim]
          · exact Or.inr rfl)
      (two_le_length_of_mem_interior r_wa ((mem_support_append_iff q3' _ z).2 (Or.inr (by simp))) hwz.symm (fun h => R.hzK₁ (h ▸ R.hK₁_a)))
  -- Helper: in Type I with `s₀ = 1`, `u₁` and `w₁` are BOTH good!
  have hgood_u_s1 : ∀ {b₁ b₂ b₃ : V} (R : WMDecompG G z b₁ b₂ b₃),
      G.neighborFinset z = {b₁, b₂, b₃} → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      R.B₁.card = 1 → R.B₂.card = 1 → G.Adj R.u₁ R.w₁ → IsGoodVertex G R.u₁ := by
    intro b₁ b₂ b₃ R hzn h12' h13' h23' hb1 hb2 hsuw
    obtain ⟨_, _, huw, hu12, hu23, hw12, hw23, _, _⟩ := branch_edge_count_type1 h3 R hzn h12' h13' h23' hb1 hb2
    have hbz1 : G.Adj b₁ z := ((SimpleGraph.mem_neighborFinset G z b₁).1 (hzn.symm ▸ by simp)).symm
    have hbz2 : G.Adj b₂ z := ((SimpleGraph.mem_neighborFinset G z b₂).1 (hzn.symm ▸ by simp)).symm
    have huK₁ : R.u₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₁
    have hwK₁ : R.w₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₂ h R.hw₁
    have huK₂ : R.u₁ ∉ R.K₂ := fun h => Finset.disjoint_left.1 R.hK₂B₁ h R.hu₁
    have hwK₂ : R.w₁ ∉ R.K₂ := fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₁
    have huz : R.u₁ ≠ z := (not_mem_of_eq_mem R.hzB₁ R.hu₁).symm
    have hwz : R.w₁ ≠ z := (not_mem_of_eq_mem R.hzB₂ R.hw₁).symm
    obtain ⟨t1, ht1K, hut1, q1, hq1p, ht1q, hq1i⟩ := (path_in_branch_hitting_neighbor h3 huw huz hwz
      huK₁ hwK₁ R.hzK₁ R.hK₁_a R.hbound₁ R.hp₁_path R.ha₁_p₁ R.hp₁_in).2
    obtain ⟨t2, ht2K, hut2, q2, hq2p, ht2q, hq2i⟩ := (path_in_branch_hitting_neighbor h3
      (by rwa [← hu12, ← hw12]) (by rwa [← hu12]) (by rwa [← hw12])
      (by rwa [← hu12]) (by rwa [← hw12]) R.hzK₂ R.hK₂_a R.hbound₂ R.hp₂_path R.ha₂_p₂ R.hp₂_in).2
    let q2' : G.Walk R.w₁ b₂ := q2.copy hw12.symm rfl
    have hq2'p : q2'.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq2p.support_nodup
    have hq2'i : ∀ x ∈ q2'.support, x = R.w₁ ∨ x ∈ R.K₂ := fun x hx => by
      rw [Walk.support_copy] at hx; rcases hq2i x hx with h | h <;> [exact Or.inl (hw12 ▸ h); exact Or.inr h]
    let p_a : G.Walk b₁ b₂ := .cons hbz1 (.cons hbz2.symm .nil)
    have hpa : p_a.IsPath := by rw [Walk.isPath_def]; simp [p_a, G.ne_of_adj hbz1, G.ne_of_adj hbz2.symm, h12']
    let p1 : G.Walk R.w₁ b₂ := q1.append p_a
    have hq1p' : q1.IsPath := hq1p
    let hpa_aux : p_a.IsPath := hpa
    have hpa' : p_a.IsPath := hpa_aux
    have hp1 : p1.IsPath := isPath_append_of_inter hq1p' hpa' fun x hx1 hx2 => by
      simp only [p_a, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hq1i x hx1 with hxw | hK1 <;> rcases hx2 with hxb1 | hxz | hxb2
      · exact (hwK₁ (mem_of_eq_mem (hxw.symm.trans hxb1) R.hK₁_a)).elim
      · exact (hwz (hxw.symm.trans hxz)).elim
      · exact (hwK₂ (mem_of_eq_mem (hxw.symm.trans hxb2) R.hK₂_a)).elim
      · exact hxb1
      · exact (R.hzK₁ (mem_of_eq_mem hxz.symm hK1)).elim
      · exact (Finset.disjoint_left.1 R.hK12 hK1 (mem_of_eq_mem hxb2 R.hK₂_a)).elim
    have hcyc : (p1.append q2'.reverse).IsCycle := isCycle_append_of_inter hp1 hq2'p.reverse
      (not_mem_of_eq_mem hwK₂ R.hK₂_a)
      (by have hq1_pos : 1 ≤ q1.length := by
            by_contra h0; push Not at h0
            exact hwK₁ (mem_of_eq_mem (Walk.eq_of_length_eq_zero (by omega : q1.length = 0)) R.hK₁_a)
          simp only [p1, p_a, Walk.length_append, Walk.length_cons, Walk.length_nil, Walk.length_reverse]; omega)
      fun x hx1 hx2 => by
        rw [Walk.support_reverse, List.mem_reverse] at hx2
        rcases (mem_support_append_iff q1 p_a x).1 hx1 with h1 | h2
        · rcases hq1i x h1 with hxw | hK1 <;> rcases hq2'i x hx2 with hxw2 | hK2
          · exact Or.inl hxw
          · exact (hwK₂ (mem_of_eq_mem hxw.symm hK2)).elim
          · exact (hwK₁ (mem_of_eq_mem hxw2.symm hK1)).elim
          · exact (Finset.disjoint_left.1 R.hK12 hK1 hK2).elim
        · simp only [p_a, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
          rcases h2 with hxb1 | hxz | hxb2 <;> rcases hq2'i x hx2 with hxw2 | hK2
          · exact (hwK₁ (mem_of_eq_mem (hxw2.symm.trans hxb1) R.hK₁_a)).elim
          · exact (Finset.disjoint_left.1 R.hK12 (mem_of_eq_mem hxb1 R.hK₁_a) hK2).elim
          · exact (hwz (hxw2.symm.trans hxz)).elim
          · exact (R.hzK₂ (mem_of_eq_mem hxz.symm hK2)).elim
          · exact (hwK₂ (mem_of_eq_mem (hxw2.symm.trans hxb2) R.hK₂_a)).elim
          · exact Or.inr hxb2
    refine isGoodVertex_of_three_subset hcyc ?_
      (fun h => hwK₁ (mem_of_eq_mem h ht1K)) (fun h => hwK₂ (mem_of_eq_mem h ht2K))
      (disjoint_ne R.hK12 ht1K ht2K)
      ⟨(mem_support_append_iff p1 q2'.reverse R.w₁).2 (Or.inl ((mem_support_append_iff q1 p_a R.w₁).2 (Or.inl (Walk.start_mem_support q1)))), hsuw⟩
      ⟨(mem_support_append_iff p1 q2'.reverse t1).2 (Or.inl ((mem_support_append_iff q1 p_a t1).2 (Or.inl ht1q))), hut1⟩
      ⟨(mem_support_append_iff p1 q2'.reverse t2).2 (Or.inr (by rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy]; exact ht2q)), hu12 ▸ hut2⟩
    rw [mem_support_append_iff]; rintro (h1 | h2)
    · rcases (mem_support_append_iff q1 p_a R.u₁).1 h1 with h1' | h2'
      · rcases hq1i R.u₁ h1' with h | h <;> [exact huw h; exact huK₁ h]
      · simp only [p_a, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2'
        rcases h2' with h | h | h
        · exact huK₁ (h.symm ▸ R.hK₁_a)
        · exact huz h
        · exact huK₂ (h.symm ▸ R.hK₂_a)
    · rw [Walk.support_reverse, List.mem_reverse] at h2
      rcases hq2'i R.u₁ h2 with h | h <;> [exact huw h; exact huK₂ h]
  -- Now run the clean exact deficit count!
  obtain ⟨_, _, huw, hu12, hu23, hw12, hw23, hcv, hec⟩ := branch_edge_count_type1 h3 W hz_n h12 h13 h23 hB1 hB2
  let F₁ : Finset V := W.K₁ ∪ {W.u₁, W.w₁}
  let F₂ : Finset V := W.K₂ ∪ {W.u₁, W.w₁}
  let F₃ : Finset V := W.K₃ ∪ {W.u₁, W.w₁}
  have huK₁ : W.u₁ ∉ W.K₁ := fun h => Finset.disjoint_left.1 W.hK₁B₁ h W.hu₁
  have hwK₁ : W.w₁ ∉ W.K₁ := fun h => Finset.disjoint_left.1 W.hK₁B₂ h W.hw₁
  have huK₂ : W.u₁ ∉ W.K₂ := fun h => Finset.disjoint_left.1 W.hK₂B₁ h W.hu₁
  have hwK₂ : W.w₁ ∉ W.K₂ := fun h => Finset.disjoint_left.1 W.hK₂B₂ h W.hw₁
  have huK₃ : W.u₁ ∉ W.K₃ := fun h => Finset.disjoint_left.1 W.hK₃B₁ h W.hu₁
  have hwK₃ : W.w₁ ∉ W.K₃ := fun h => Finset.disjoint_left.1 W.hK₃B₂ h W.hw₁
  let d₁ : ℤ := 2 * (W.K₁.card : ℤ) + 1 - (edgesIn G F₁).card
  let d₂ : ℤ := 2 * (W.K₂.card : ℤ) + 1 - (edgesIn G F₂).card
  let d₃ : ℤ := 2 * (W.K₃.card : ℤ) + 1 - (edgesIn G F₃).card
  let s₀ : ℕ := if G.Adj W.u₁ W.w₁ then 1 else 0
  have hd_sum : d₁ + d₂ + d₃ = (if G.edgeFinset.card = 2 * Fintype.card V - 2 then 2 else 1) - 2 * (s₀ : ℤ) := by
    have hv : 3 ≤ Fintype.card V := by omega
    have h1 : d₁ + d₂ + d₃ = 2 * (Fintype.card V : ℤ) - G.edgeFinset.card - 2 * (s₀ : ℤ) := by
      dsimp only [d₁, d₂, d₃, s₀, F₁, F₂, F₃]; omega
    rcases he with he2 | he1
    · rw [ite_eq_left he2]; omega
    · have hne : G.edgeFinset.card ≠ 2 * Fintype.card V - 2 := by omega
      rw [ite_eq_right hne]; omega
  -- Helper: `dᵢ ≤ -2` gives `5` in `Fᵢ` via `ih.2`!
  have hdense5 : ∀ (K : Finset V), W.u₁ ∉ K → W.w₁ ∉ K → K.card + 2 < n →
      2 * K.card + 3 ≤ (edgesIn G (K ∪ {W.u₁, W.w₁})).card → 5 ≤ (goodSet G).card :=
    fun K huK hwK hltK hd => by
      let S := K ∪ {W.u₁, W.w₁}
      have hSc : S.card = K.card + 2 := by rw [Finset.card_union_of_disjoint (by simp [huK, hwK]), Finset.card_pair huw]
      have hS5 : 5 ≤ S.card := by
        by_contra hlt5; have hb := card_edgesIn_le_choose2 G S
        have hc : K.card = 0 ∨ K.card = 1 ∨ K.card = 2 := by omega
        rcases hc with hc | hc | hc
        · rw [hSc, hc] at hb; dsimp only [S] at hb; rw [hc] at hd; omega
        · rw [hSc, hc] at hb; dsimp only [S] at hb; rw [hc] at hd; omega
        · rw [hSc, hc] at hb; dsimp only [S] at hb; rw [hc] at hd; omega
      have hS_ft : Fintype.card (S : Set V) = S.card := finset_card_coe_set S
      exact (ih.2 (S : Set V) (G.induce (S : Set V)) (by rw [hS_ft]; omega) (by rw [hS_ft]; exact hS5)
        (by rw [card_edgeFinset_induce_eq_card_edgesIn, hS_ft, hSc]; dsimp only [S]; omega)).trans
        (card_goodSet_induce_le_inter.trans (Finset.card_le_card Finset.inter_subset_left))
  have hlt1 : W.K₁.card + 2 < n := by have := Finset.card_pos.2 ⟨a₂, W.hK₂_a⟩; have := Finset.card_pos.2 ⟨a₃, W.hK₃_a⟩; omega
  have hlt2 : W.K₂.card + 2 < n := by have := Finset.card_pos.2 ⟨a₁, W.hK₁_a⟩; have := Finset.card_pos.2 ⟨a₃, W.hK₃_a⟩; omega
  have hlt3 : W.K₃.card + 2 < n := by have := Finset.card_pos.2 ⟨a₁, W.hK₁_a⟩; have := Finset.card_pos.2 ⟨a₂, W.hK₂_a⟩; omega
  by_cases hd1m2 : d₁ ≤ -2; · exact hdense5 W.K₁ huK₁ hwK₁ hlt1 (by dsimp only [d₁, F₁] at hd1m2; omega)
  by_cases hd2m2 : d₂ ≤ -2; · exact hdense5 W.K₂ huK₂ hwK₂ hlt2 (by dsimp only [d₂, F₂] at hd2m2; omega)
  by_cases hd3m2 : d₃ ≤ -2; · exact hdense5 W.K₃ huK₃ hwK₃ hlt3 (by dsimp only [d₃, F₃] at hd3m2; omega)
  -- Helper: when `s₀ = 0`, `¬ G.Adj W.u₁ W.w₁`, we get `t_u ∈ K₃` and `t_w ∈ K₂` AND `branch_good_ge_one_d1_nonadj`!
  have hbranch_s0 : ∀ {b₁ b₂ b₃ : V} (R : WMDecompG G z b₁ b₂ b₃),
      G.neighborFinset z = {b₁, b₂, b₃} → b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      R.B₁.card = 1 → R.B₂.card = 1 → ¬ G.Adj R.u₁ R.w₁ →
      ((edgesIn G (R.K₁ ∪ {R.u₁, R.w₁})).card = 2 * R.K₁.card + 1 →
        4 ≤ (goodSet G ∩ (R.K₁ ∪ {R.u₁, R.w₁})).card ∨
        (2 ≤ (goodSet G ∩ R.K₁).card ∧ 3 ≤ (goodSet G ∩ (R.K₁ ∪ {R.u₁, R.w₁})).card)) ∧
      ((edgesIn G (R.K₁ ∪ {R.u₁, R.w₁})).card = 2 * R.K₁.card →
        (2 * R.K₂.card + 1 ≤ (edgesIn G (R.K₂ ∪ {R.u₁, R.w₁})).card ∨
         2 * R.K₃.card + 1 ≤ (edgesIn G (R.K₃ ∪ {R.u₁, R.w₁})).card) →
        5 ≤ (goodSet G).card ∨ 1 ≤ (goodSet G ∩ R.K₁).card) := by
    intro b₁ b₂ b₃ R hzn h12' h13' h23' hb1 hb2 hnsuw
    obtain ⟨_, _, huw', hu12', hu23', hw12', hw23', hcv', _⟩ := branch_edge_count_type1 h3 R hzn h12' h13' h23' hb1 hb2
    have hbz1 : G.Adj b₁ z := ((SimpleGraph.mem_neighborFinset G z b₁).1 (hzn.symm ▸ by simp)).symm
    have hbz2 : G.Adj b₂ z := ((SimpleGraph.mem_neighborFinset G z b₂).1 (hzn.symm ▸ by simp)).symm
    have hbz3 : G.Adj b₃ z := ((SimpleGraph.mem_neighborFinset G z b₃).1 (hzn.symm ▸ by simp)).symm
    have huK₁' : R.u₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₁ h R.hu₁
    have hwK₁' : R.w₁ ∉ R.K₁ := fun h => Finset.disjoint_left.1 R.hK₁B₂ h R.hw₁
    have huK₂' : R.u₁ ∉ R.K₂ := fun h => Finset.disjoint_left.1 R.hK₂B₁ h R.hu₁
    have hwK₂' : R.w₁ ∉ R.K₂ := fun h => Finset.disjoint_left.1 R.hK₂B₂ h R.hw₁
    have huK₃' : R.u₁ ∉ R.K₃ := fun h => Finset.disjoint_left.1 R.hK₃B₁ h R.hu₁
    have hwK₃' : R.w₁ ∉ R.K₃ := fun h => Finset.disjoint_left.1 R.hK₃B₂ h R.hw₁
    have huz' : R.u₁ ≠ z := (not_mem_of_eq_mem R.hzB₁ R.hu₁).symm
    have hwz' : R.w₁ ≠ z := (not_mem_of_eq_mem R.hzB₂ R.hw₁).symm
    have hltK' : R.K₁.card + 3 < n := by
      have := Finset.card_pos.2 ⟨b₂, R.hK₂_a⟩; have := Finset.card_pos.2 ⟨b₃, R.hK₃_a⟩; omega
    -- `t_w ∈ K₂` adj to `w₁` on `q2 : u₁ → b₂`, and `t_u ∈ K₃` adj to `u₁` on `q3 : w₁ → b₃`!
    obtain ⟨tw, htwK, hwtw, q2, hq2p, htwq, hq2i⟩ := (path_in_branch_hitting_neighbor h3
      (by rwa [← hu12', ← hw12']) (by rwa [← hu12']) (by rwa [← hw12'])
      (by rwa [← hu12']) (by rwa [← hw12']) R.hzK₂ R.hK₂_a R.hbound₂ R.hp₂_path R.ha₂_p₂ R.hp₂_in).1
    obtain ⟨tu, htuK, hutu, q3, hq3p, htuq, hq3i⟩ := (path_in_branch_hitting_neighbor h3
      (by rw [← hu23', ← hu12', ← hw23', ← hw12']; exact huw') (by rw [← hu23', ← hu12']; exact huz') (by rw [← hw23', ← hw12']; exact hwz')
      (by rw [← hu23', ← hu12']; exact huK₃') (by rw [← hw23', ← hw12']; exact hwK₃') R.hzK₃ R.hK₃_a R.hbound₃ R.hp₃_path R.ha₃_p₃ R.hp₃_in).2
    let q2' : G.Walk R.u₁ b₂ := q2.copy hu12'.symm rfl
    let q3' : G.Walk R.w₁ b₃ := q3.copy (hw12'.trans hw23').symm rfl
    have hq2'p : q2'.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq2p.support_nodup
    have hq3'p : q3'.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq3p.support_nodup
    have hq2'i : ∀ x ∈ q2'.support, x = R.u₁ ∨ x ∈ R.K₂ := fun x hx => by
      rw [Walk.support_copy] at hx; rcases hq2i x hx with h | h <;> [exact Or.inl (hu12' ▸ h); exact Or.inr h]
    have hq3'i : ∀ x ∈ q3'.support, x = R.w₁ ∨ x ∈ R.K₃ := fun x hx => by
      rw [Walk.support_copy] at hx; rcases hq3i x hx with h | h <;> [exact Or.inl ((hw12'.trans hw23') ▸ h); exact Or.inr h]
    let r_ua : G.Walk R.u₁ b₁ := q2'.append (.cons hbz2 (.cons hbz1.symm .nil))
    let r_wa : G.Walk R.w₁ b₁ := q3'.append (.cons hbz3 (.cons hbz1.symm .nil))
    let r_uw : G.Walk R.u₁ R.w₁ := q2'.append (.cons hbz2 (.cons hbz3.symm q3'.reverse))
    have hb2z_p : (Walk.cons hbz2 (Walk.cons hbz1.symm Walk.nil) : G.Walk b₂ b₁).IsPath := by
      rw [Walk.isPath_def]; simp [G.ne_of_adj hbz2, G.ne_of_adj hbz1.symm, h12'.symm]
    have hb3z_p : (Walk.cons hbz3 (Walk.cons hbz1.symm Walk.nil) : G.Walk b₃ b₁).IsPath := by
      rw [Walk.isPath_def]; simp [G.ne_of_adj hbz3, G.ne_of_adj hbz1.symm, h13'.symm]
    have hrua : r_ua.IsPath := isPath_append_of_inter hq2'p hb2z_p fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hq2'i x hx1 with hxu | hK2 <;> rcases hx2 with hxb | hxz | hxb1
      · exact (huK₂' (mem_of_eq_mem (hxu.symm.trans hxb) R.hK₂_a)).elim
      · exact (huz' (hxu.symm.trans hxz)).elim
      · exact (huK₁' (mem_of_eq_mem (hxu.symm.trans hxb1) R.hK₁_a)).elim
      · exact hxb
      · exact (R.hzK₂ (mem_of_eq_mem hxz.symm hK2)).elim
      · exact (Finset.disjoint_left.1 R.hK12 (mem_of_eq_mem hxb1 R.hK₁_a) hK2).elim
    have hrwa : r_wa.IsPath := isPath_append_of_inter hq3'p hb3z_p fun x hx1 hx2 => by
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
      rcases hq3'i x hx1 with hxw | hK3 <;> rcases hx2 with hxb | hxz | hxb1
      · exact (hwK₃' (mem_of_eq_mem (hxw.symm.trans hxb) R.hK₃_a)).elim
      · exact (hwz' (hxw.symm.trans hxz)).elim
      · exact (hwK₁' (mem_of_eq_mem (hxw.symm.trans hxb1) R.hK₁_a)).elim
      · exact hxb
      · exact (R.hzK₃ (mem_of_eq_mem hxz.symm hK3)).elim
      · exact (Finset.disjoint_left.1 R.hK13 (mem_of_eq_mem hxb1 R.hK₁_a) hK3).elim
    have hmid_p : (Walk.cons hbz2 (Walk.cons hbz3.symm q3'.reverse) : G.Walk b₂ R.w₁).IsPath := by
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, by rw [Walk.support_reverse]; exact List.nodup_reverse.2 hq3'p.support_nodup⟩
      · simp only [List.mem_cons, Walk.support_reverse, List.mem_reverse, not_or]
        exact ⟨G.ne_of_adj hbz2, fun hm => by
          rcases hq3'i b₂ hm with h | h <;> [exact hwK₂' (mem_of_eq_mem h.symm R.hK₂_a); exact Finset.disjoint_left.1 R.hK23 R.hK₂_a h]⟩
      · rw [Walk.support_reverse, List.mem_reverse]; intro hm
        rcases hq3'i z hm with h | h <;> [exact hwz' h.symm; exact R.hzK₃ h]
    have hruw : r_uw.IsPath := isPath_append_of_inter hq2'p hmid_p fun x hx1 hx2 => by
      simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx2
      rcases hq2'i x hx1 with hxu | hK2 <;> rcases hx2 with hxb | hxz | h3'
      · exact (huK₂' (mem_of_eq_mem (hxu.symm.trans hxb) R.hK₂_a)).elim
      · exact (huz' (hxu.symm.trans hxz)).elim
      · rcases hq3'i x h3' with hxw | hK3
        · exact (huw' (hxu.symm.trans hxw)).elim
        · exact (huK₃' (mem_of_eq_mem hxu.symm hK3)).elim
      · exact hxb
      · exact (R.hzK₂ (mem_of_eq_mem hxz.symm hK2)).elim
      · rcases hq3'i x h3' with hxw | hK3
        · exact (hwK₂' (mem_of_eq_mem hxw.symm hK2)).elim
        · exact (Finset.disjoint_left.1 R.hK23 hK2 hK3).elim
    have hruw_int : ∀ x ∈ r_uw.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.u₁ ∨ x = R.w₁ := fun x hx hxS => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases (mem_support_append_iff q2' _ x).1 hx with h1 | h2
      · rcases hq2'i x h1 with rfl | hK2
        · exact Or.inl rfl
        · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK12 h hK2).elim; exact (huK₂' (h ▸ hK2)).elim; exact (hwK₂' (h ▸ hK2)).elim]
      · simp only [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2
        rcases h2 with rfl | rfl | h3'
        · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK12 h R.hK₂_a).elim; exact (huK₂' (h ▸ R.hK₂_a)).elim; exact (hwK₂' (h ▸ R.hK₂_a)).elim]
        · rcases hxS with h | h | h <;> [exact (R.hzK₁ h).elim; exact (huz' h.symm).elim; exact (hwz' h.symm).elim]
        · rcases hq3'i x h3' with rfl | hK3
          · exact Or.inr rfl
          · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK13 h hK3).elim; exact (huK₃' (h ▸ hK3)).elim; exact (hwK₃' (h ▸ hK3)).elim]
    have hrua_int : ∀ x ∈ r_ua.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.u₁ ∨ x = b₁ := fun x hx hxS => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases (mem_support_append_iff q2' _ x).1 hx with h1 | h2
      · rcases hq2'i x h1 with rfl | hK2
        · exact Or.inl rfl
        · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK12 h hK2).elim; exact (huK₂' (h ▸ hK2)).elim; exact (hwK₂' (h ▸ hK2)).elim]
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK12 h R.hK₂_a).elim; exact (huK₂' (h ▸ R.hK₂_a)).elim; exact (hwK₂' (h ▸ R.hK₂_a)).elim]
        · rcases hxS with h | h | h <;> [exact (R.hzK₁ h).elim; exact (huz' h.symm).elim; exact (hwz' h.symm).elim]
        · exact Or.inr rfl
    have hrwa_int : ∀ x ∈ r_wa.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.w₁ ∨ x = b₁ := fun x hx hxS => by
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxS
      rcases (mem_support_append_iff q3' _ x).1 hx with h1 | h2
      · rcases hq3'i x h1 with rfl | hK3
        · exact Or.inl rfl
        · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK13 h hK3).elim; exact (huK₃' (h ▸ hK3)).elim; exact (hwK₃' (h ▸ hK3)).elim]
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK13 h R.hK₃_a).elim; exact (huK₃' (h ▸ R.hK₃_a)).elim; exact (hwK₃' (h ▸ R.hK₃_a)).elim]
        · rcases hxS with h | h | h <;> [exact (R.hzK₁ h).elim; exact (huz' h.symm).elim; exact (hwz' h.symm).elim]
        · exact Or.inr rfl
    constructor
    · intro hf1
      have hm2 : 2 ≤ R.K₁.card := by
        by_contra hlt2
        have hm1 : R.K₁.card = 1 := by have := Finset.card_pos.2 ⟨b₁, R.hK₁_a⟩; omega
        exact hnsuw (branch_d0_m1_adj_uw h3 huK₁' hwK₁' hm1 R.hK₁_a R.hbound₁ hf1)
      have h2K := two_good_in_K_of_d0_nonadj ih.1 huw' huK₁' hwK₁' hm2 (by omega) hnsuw hf1 r_uw hruw hruw_int
      have hopt := good_of_addApex_d0 ih.1 huw' huK₁' hwK₁' R.hK₁_a hm2 hltK' hf1
        (branch_degK_ge_three h3 R.hbound₁) r_uw hruw hruw_int
        (t_a := z) ((mem_support_append_iff q2' _ z).2 (Or.inr (by simp)))
        (fun hm => by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h | h | h <;> [exact R.hzK₁ h; exact huz' h.symm; exact hwz' h.symm])
        hbz1 r_ua hrua hrua_int (two_le_length_of_mem_interior r_ua ((mem_support_append_iff q2' _ z).2 (Or.inr (by simp))) huz'.symm (fun h => R.hzK₁ (h ▸ R.hK₁_a)))
        r_wa hrwa hrwa_int (two_le_length_of_mem_interior r_wa ((mem_support_append_iff q3' _ z).2 (Or.inr (by simp))) hwz'.symm (fun h => R.hzK₁ (h ▸ R.hK₁_a)))
        (some (⟨tu, (mem_support_append_iff q3' _ tu).2 (Or.inl (by rw [Walk.support_copy]; exact htuq)),
                fun hm => by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h | h | h <;> [exact Finset.disjoint_left.1 R.hK13 h htuK; exact huK₃' (h ▸ htuK); exact hwK₃' (h ▸ htuK)],
                (hu12'.trans hu23') ▸ hutu⟩,
               ⟨tw, (mem_support_append_iff q2' _ tw).2 (Or.inl (by rw [Walk.support_copy]; exact htwq)),
                fun hm => by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with h | h | h <;> [exact Finset.disjoint_left.1 R.hK12 h htwK; exact huK₂' (h ▸ htwK); exact hwK₂' (h ▸ htwK)],
                hw12' ▸ hwtw⟩))
      exact hopt.imp id (fun h => ⟨h2K, h.2 rfl⟩)
    · intro hf1 hd23
      by_cases hboth : G.Adj R.u₁ b₁ ∧ G.Adj R.w₁ b₁
      · -- `b₁` is good via `branch_structure_nonadj` on any `j ∈ {2, 3}` with `dⱼ ≤ 0` (or `ih.2` gives `5` in `Kⱼ`)!
        have hb1_of_F : ∀ {c₂ c₃ : V} {K₂ K₃ : Finset V}
            {p₂ : G.Walk R.u₁ R.w₁} {q₃w : G.Walk R.w₁ c₃} {q₃u : G.Walk R.u₁ c₃},
            c₂ ≠ c₃ → b₁ ≠ c₂ → b₁ ≠ c₃ →
            c₂ ∈ K₂ → c₃ ∈ K₃ → R.u₁ ∉ K₂ → R.w₁ ∉ K₂ → R.u₁ ∉ K₃ → R.w₁ ∉ K₃ →
            z ∉ K₂ → z ∉ K₃ → Disjoint R.K₁ K₂ → Disjoint R.K₁ K₃ → Disjoint K₂ K₃ →
            G.Adj c₂ z → G.Adj c₃ z →
            (∀ x ∈ p₂.support, x = R.u₁ ∨ x = R.w₁ ∨ x ∈ K₂) →
            q₃w.IsPath → (∀ x ∈ q₃w.support, x = R.w₁ ∨ x ∈ K₃) →
            q₃u.IsPath → (∀ x ∈ q₃u.support, x = R.u₁ ∨ x ∈ K₃) →
            2 * K₂.card + 1 ≤ (edgesIn G (K₂ ∪ {R.u₁, R.w₁})).card →
            (∀ x ∈ K₂, ∀ y : V, G.Adj x y → y ∈ K₂ ∨ y = R.u₁ ∨ y = R.w₁ ∨ (x = c₂ ∧ y = z)) →
            5 ≤ (goodSet G).card ∨ 1 ≤ (goodSet G ∩ R.K₁).card := by
          intro c₂ c₃ K₂ K₃ p₂ q₃w q₃u hc23 hb1c2 hb1c3 hc2K hc3K huK2 hwK2 huK3 hwK3 hzK2 hzK3
            hK1K2 hK1K3 hK2K3 hcz2 hcz3 hp2i hq3wp hq3wi hq3up hq3ui heK2 hbdK2
          have hm2_2 : 2 ≤ K₂.card := by
            by_contra hlt2
            have hm1_2 : K₂.card = 1 := by have := Finset.card_pos.2 ⟨c₂, hc2K⟩; omega
            have hK2eq : K₂ = {c₂} := (branch_m1_adj h3 hm1_2 hc2K hbdK2).1
            have hsub : edgesIn G (K₂ ∪ {R.u₁, R.w₁}) ⊆ {s(R.u₁, c₂), s(R.w₁, c₂)} := fun e he => by
              rw [mem_edgesIn] at he
              induction e using Sym2.ind with | _ x y =>
              have hx := he.2 x (by simp); have hy := he.2 y (by simp)
              simp only [hK2eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> first
                | exact (G.loopless.irrefl _ he.1).elim
                | exact (hnsuw he.1).elim | exact (hnsuw he.1.symm).elim
                | simp [Sym2.eq_swap]
            have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
            omega
          have hlt_K2 : K₂.card < n := by
            have hle := Finset.card_le_univ (K₂ ∪ {R.u₁, R.w₁, z})
            have hdisj : Disjoint K₂ ({R.u₁, R.w₁, z} : Finset V) :=
              Finset.disjoint_left.2 fun x hx1 hx2 => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
                rcases hx2 with rfl | rfl | rfl <;> [exact huK2 hx1; exact hwK2 hx1; exact hzK2 hx1]
            have hc3 : ({R.u₁, R.w₁, z} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [huw', huz']), Finset.card_pair hwz']
            rw [Finset.card_union_of_disjoint hdisj, hc3] at hle; omega
          have hclose : ∀ {u0 w0 : V} {q0 : G.Walk w0 c₃} {r₂ : G.Walk c₂ w0},
              u0 ≠ w0 → u0 ≠ z → w0 ≠ z →
              u0 ∉ R.K₁ → w0 ∉ R.K₁ → u0 ∉ K₂ → w0 ∉ K₂ → u0 ∉ K₃ → w0 ∉ K₃ →
              G.Adj b₁ u0 → G.Adj b₁ w0 →
              q0.IsPath → (∀ x ∈ q0.support, x = w0 ∨ x ∈ K₃) →
              r₂.IsPath → u0 ∈ r₂.support →
              (∀ x ∈ r₂.support, x = u0 ∨ x = w0 ∨ x ∈ K₂) →
              1 ≤ (goodSet G ∩ R.K₁).card := by
            intro u0 w0 q0 r₂ huw0 huz0 hwz0 huK10 hwK10 huK20 hwK20 huK30 hwK30
              hbu0 hbw0 hq0p hq0i hr2p hu0r hr2i
            let r_back : G.Walk w0 c₂ := q0.append (.cons hcz3 (.cons hcz2.symm .nil))
            have hr_back_p : r_back.IsPath := isPath_append_of_inter hq0p
              (by rw [Walk.isPath_def]; simp [G.ne_of_adj hcz3, G.ne_of_adj hcz2.symm, hc23.symm])
              fun x hx1 hx2 => by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
                rcases hq0i x hx1 with hxw | hK3 <;> rcases hx2 with hxc3 | hxz | hxc2
                · exact (hwK30 (mem_of_eq_mem (hxw.symm.trans hxc3) hc3K)).elim
                · exact (hwz0 (hxw.symm.trans hxz)).elim
                · exact (hwK20 (mem_of_eq_mem (hxw.symm.trans hxc2) hc2K)).elim
                · exact hxc3
                · exact (hzK3 (mem_of_eq_mem hxz.symm hK3)).elim
                · exact (Finset.disjoint_left.1 hK2K3 (mem_of_eq_mem hxc2 hc2K) hK3).elim
            have hcyc : (r₂.append r_back).IsCycle := isCycle_append_of_inter hr2p hr_back_p
              (not_mem_of_eq_mem hwK20 hc2K).symm
              (by have h1 := two_le_length_of_mem_interior r_back ((mem_support_append_iff q0 _ z).2 (Or.inr (by simp))) hwz0.symm (not_mem_of_eq_mem hzK2 hc2K)
                  have h2 := two_le_length_of_mem_interior r₂ hu0r (not_mem_of_eq_mem huK20 hc2K) huw0
                  omega)
              fun x hx1 hx2 => by
                rcases (mem_support_append_iff q0 _ x).1 hx2 with h1 | h2
                · rcases hq0i x h1 with hxw | hK3 <;> rcases hr2i x hx1 with hxu | hxw2 | hK2
                  · exact (huw0 (hxu.symm.trans hxw)).elim
                  · exact Or.inr hxw
                  · exact (hwK20 (mem_of_eq_mem hxw.symm hK2)).elim
                  · exact (huK30 (mem_of_eq_mem hxu.symm hK3)).elim
                  · exact (hwK30 (mem_of_eq_mem hxw2.symm hK3)).elim
                  · exact (Finset.disjoint_left.1 hK2K3 hK2 hK3).elim
                · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with hxc3 | hxz | hxc2 <;> rcases hr2i x hx1 with hxu | hxw | hK2
                  · exact (huK30 (mem_of_eq_mem (hxu.symm.trans hxc3) hc3K)).elim
                  · exact (hwK30 (mem_of_eq_mem (hxw.symm.trans hxc3) hc3K)).elim
                  · exact (Finset.disjoint_left.1 hK2K3 hK2 (mem_of_eq_mem hxc3 hc3K)).elim
                  · exact (huz0 (hxu.symm.trans hxz)).elim
                  · exact (hwz0 (hxw.symm.trans hxz)).elim
                  · exact (hzK2 (mem_of_eq_mem hxz.symm hK2)).elim
                  · exact (huK20 (mem_of_eq_mem (hxu.symm.trans hxc2) hc2K)).elim
                  · exact (hwK20 (mem_of_eq_mem (hxw.symm.trans hxc2) hc2K)).elim
                  · exact Or.inl hxc2
            have hgb1 : IsGoodVertex G b₁ := isGoodVertex_of_three_subset hcyc
              (by rw [mem_support_append_iff]; rintro (h1 | h2)
                  · rcases hr2i b₁ h1 with h | h | h <;> [exact huK10 (mem_of_eq_mem h.symm R.hK₁_a); exact hwK10 (mem_of_eq_mem h.symm R.hK₁_a); exact Finset.disjoint_left.1 hK1K2 R.hK₁_a h]
                  · rcases (mem_support_append_iff q0 _ b₁).1 h2 with h2' | h2'
                    · rcases hq0i b₁ h2' with h | h <;> [exact hwK10 (mem_of_eq_mem h.symm R.hK₁_a); exact Finset.disjoint_left.1 hK1K3 R.hK₁_a h]
                    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2'
                      rcases h2' with h | h | h <;> [exact hb1c3 h; exact R.hzK₁ (mem_of_eq_mem h.symm R.hK₁_a); exact hb1c2 h])
              huw0 huz0 hwz0
              ⟨(mem_support_append_iff r₂ r_back u0).2 (Or.inl hu0r), hbu0⟩
              ⟨(mem_support_append_iff r₂ r_back w0).2 (Or.inl (Walk.end_mem_support r₂)), hbw0⟩
              ⟨(mem_support_append_iff r₂ r_back z).2 (Or.inr ((mem_support_append_iff q0 _ z).2 (Or.inr (by simp)))), hbz1⟩
            exact Finset.card_pos.2 ⟨b₁, Finset.mem_inter.2 ⟨(mem_goodSet G b₁).2 hgb1, R.hK₁_a⟩⟩
          have hdeg1_step : ∀ {u0 w0 c0 : V} {q0 : G.Walk w0 c₃},
              u0 ≠ w0 → u0 ≠ z → w0 ≠ z →
              u0 ∉ R.K₁ → w0 ∉ R.K₁ → u0 ∉ K₂ → w0 ∉ K₂ → u0 ∉ K₃ → w0 ∉ K₃ →
              G.Adj b₁ u0 → G.Adj b₁ w0 →
              q0.IsPath → (∀ x ∈ q0.support, x = w0 ∨ x ∈ K₃) →
              c0 ∈ K₂ → c0 ≠ c₂ → G.neighborFinset w0 ∩ K₂ = {c0} →
              IsTwoConnectedSet G (K₂ ∪ {u0}) →
              1 ≤ (goodSet G ∩ R.K₁).card := by
            intro u0 w0 c0 q0 huw0 huz0 hwz0 huK10 hwK10 huK20 hwK20 huK30 hwK30
              hbu0 hbw0 hq0p hq0i hc0K hc0c2 hw0nb h2Ku
            have hw0c0 : G.Adj c0 w0 := ((SimpleGraph.mem_neighborFinset G w0 c0).1 (Finset.mem_inter.1 (by rw [hw0nb]; simp)).1).symm
            obtain ⟨r0, hr0p, hu0r, hr0S⟩ := path_through_vertex_of_two_connected_set h2Ku
              (Finset.mem_union_left _ hc2K) (Finset.mem_union_left _ hc0K) (Finset.mem_union_right _ (by simp))
              hc0c2.symm (not_mem_of_eq_mem huK20 hc2K).symm (not_mem_of_eq_mem huK20 hc0K).symm
            let r₂ : G.Walk c₂ w0 := r0.append (.cons hw0c0 .nil)
            have hr2p : r₂.IsPath := isPath_append_of_inter hr0p (by rw [Walk.isPath_def]; simp [G.ne_of_adj hw0c0])
              fun x hx1 hx2 => by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx2
                rcases hx2 with hxc0 | hxw0
                · exact hxc0
                · exfalso; have hm := hr0S w0 (hxw0 ▸ hx1)
                  simp only [Finset.mem_union, Finset.mem_singleton] at hm
                  rcases hm with h | h <;> [exact hwK20 h; exact huw0 h.symm]
            exact hclose huw0 huz0 hwz0 huK10 hwK10 huK20 hwK20 huK30 hwK30 hbu0 hbw0 hq0p hq0i hr2p
              ((mem_support_append_iff r0 _ u0).2 (Or.inl hu0r))
              (fun x hx => by
                rcases (mem_support_append_iff r0 _ x).1 hx with h1 | h2
                · have hm := hr0S x h1; simp only [Finset.mem_union, Finset.mem_singleton] at hm
                  rcases hm with h | rfl <;> [exact Or.inr (Or.inr h); exact Or.inl rfl]
                · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
                  rcases h2 with rfl | rfl <;> [exact Or.inr (Or.inr hc0K); exact Or.inr (Or.inl rfl)])
          rcases branch_structure_nonadj h3 huw' huz' hwz' huK2 hwK2 hzK2 hc2K hm2_2 hnsuw p₂ hp2i hbdK2 with
            h2F | ⟨c, hcK, hca, hwnb, hKu | ⟨d, hdK, _, hunb⟩⟩ | ⟨d, hdK, hda, hunb, h2Kw⟩
          · right
            obtain ⟨r₂, hr₂p, hur, hr₂S⟩ := path_through_vertex_of_two_connected_set h2F
              (Finset.mem_union_left _ hc2K) (Finset.mem_union_right _ (by simp)) (Finset.mem_union_right _ (by simp))
              (show c₂ ≠ R.w₁ from fun h => hwK2 (by rw [← h]; exact hc2K))
              (show c₂ ≠ R.u₁ from fun h => huK2 (by rw [← h]; exact hc2K)) huw'.symm
            exact hclose huw' huz' hwz' huK₁' hwK₁' huK2 hwK2 huK3 hwK3 hboth.1.symm hboth.2.symm hq3wp hq3wi hr₂p hur
              (fun x hx => by
                have hm := hr₂S x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm; tauto)
          · right
            exact hdeg1_step huw' huz' hwz' huK₁' hwK₁' huK2 hwK2 huK3 hwK3 hboth.1.symm hboth.2.symm hq3wp hq3wi hcK hca hwnb hKu
          · left
            have heK := card_edgesIn_K_of_two_deg_one huw' huK2 hwK2 hcK hdK hnsuw hwnb hunb
            have hK5 : 5 ≤ K₂.card := by
              by_contra hlt5; have hb := card_edgesIn_le_choose2 G K₂
              have hc : K₂.card = 2 ∨ K₂.card = 3 ∨ K₂.card = 4 := by omega
              rcases hc with hc | hc | hc
              · rw [hc] at hb heK2; omega
              · rw [hc] at hb heK2; omega
              · rw [hc] at hb heK2; omega
            have hK_ft : Fintype.card (K₂ : Set V) = K₂.card := finset_card_coe_set K₂
            exact (ih.2 (K₂ : Set V) (G.induce (K₂ : Set V)) (by rw [hK_ft]; exact hlt_K2) (by rw [hK_ft]; exact hK5)
              (by rw [card_edgeFinset_induce_eq_card_edgesIn, hK_ft]; omega)).trans
              (card_goodSet_induce_le_inter.trans (Finset.card_le_card Finset.inter_subset_left))
          · right
            exact hdeg1_step huw'.symm hwz' huz' hwK₁' huK₁' hwK2 huK2 hwK3 huK3 hboth.2.symm hboth.1.symm hq3up hq3ui hdK hda hunb h2Kw
        obtain ⟨q3u, hq3up, hq3ui⟩ := takeUntil_a_in (hw12'.trans hw23' ▸ hwK₃') R.hK₃_a R.hp₃_path R.ha₃_p₃ R.hp₃_in
        obtain ⟨q2w, hq2wp, hq2wi⟩ := dropUntil_a_rev_in (hu12' ▸ huK₂') R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
        obtain ⟨q2u, hq2up, hq2ui⟩ := takeUntil_a_in (hw12' ▸ hwK₂') R.hK₂_a R.hp₂_path R.ha₂_p₂ R.hp₂_in
        rcases hd23 with hd2 | hd3
        · let p2c : G.Walk R.u₁ R.w₁ := R.p₂.copy hu12'.symm hw12'.symm
          let q3uc : G.Walk R.u₁ b₃ := q3u.copy (hu12'.trans hu23').symm rfl
          have hq3ucp : q3uc.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq3up.support_nodup
          exact hb1_of_F h23' h12' h13' R.hK₂_a R.hK₃_a huK₂' hwK₂' huK₃' hwK₃' R.hzK₂ R.hzK₃
            R.hK12 R.hK13 R.hK23 hbz2 hbz3 (p₂ := p2c) (q₃w := q3') (q₃u := q3uc)
            (fun x hx => by rw [Walk.support_copy] at hx; rcases R.hp₂_in x hx with h | h | h <;> [exact Or.inl (hu12' ▸ h); exact Or.inr (Or.inl (hw12' ▸ h)); exact Or.inr (Or.inr h)])
            hq3'p hq3'i
            hq3ucp
            (fun x hx => by rw [Walk.support_copy] at hx; rcases hq3ui x hx with h | h <;> [exact Or.inl ((hu12'.trans hu23') ▸ h); exact Or.inr h])
            hd2
            (fun x hx y hxy => by rcases R.hbound₂ x hx y hxy with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl (hu12'.symm ▸ h)); exact Or.inr (Or.inr (Or.inl (hw12'.symm ▸ h))); exact Or.inr (Or.inr (Or.inr h))])
        · let p3c : G.Walk R.u₁ R.w₁ := R.p₃.copy (hu12'.trans hu23').symm (hw12'.trans hw23').symm
          let q2wc : G.Walk R.w₁ b₂ := q2w.copy hw12'.symm rfl
          let q2uc : G.Walk R.u₁ b₂ := q2u.copy hu12'.symm rfl
          have hq2wcp : q2wc.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq2wp.support_nodup
          have hq2ucp : q2uc.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hq2up.support_nodup
          exact hb1_of_F h23'.symm h13' h12' R.hK₃_a R.hK₂_a huK₃' hwK₃' huK₂' hwK₂' R.hzK₃ R.hzK₂
            R.hK13 R.hK12 R.hK23.symm hbz3 hbz2 (p₂ := p3c) (q₃w := q2wc) (q₃u := q2uc)
            (fun x hx => by rw [Walk.support_copy] at hx; rcases R.hp₃_in x hx with h | h | h <;> [exact Or.inl ((hu12'.trans hu23') ▸ h); exact Or.inr (Or.inl ((hw12'.trans hw23') ▸ h)); exact Or.inr (Or.inr h)])
            hq2wcp
            (fun x hx => by rw [Walk.support_copy] at hx; rcases hq2wi x hx with h | h <;> [exact Or.inl (hw12' ▸ h); exact Or.inr h])
            hq2ucp
            (fun x hx => by rw [Walk.support_copy] at hx; rcases hq2ui x hx with h | h <;> [exact Or.inl (hu12' ▸ h); exact Or.inr h])
            hd3
            (fun x hx y hxy => by rcases R.hbound₃ x hx y hxy with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl ((hu12'.trans hu23').symm ▸ h)); exact Or.inr (Or.inr (Or.inl ((hw12'.trans hw23').symm ▸ h))); exact Or.inr (Or.inr (Or.inr h))])
      · right
        have hm2 : 2 ≤ R.K₁.card := by
          by_contra hlt2
          have hm1 : R.K₁.card = 1 := by have := Finset.card_pos.2 ⟨b₁, R.hK₁_a⟩; omega
          obtain ⟨_, hu, hw⟩ := branch_m1_adj h3 hm1 R.hK₁_a R.hbound₁
          exact hboth ⟨hu, hw⟩
        have hbr : (¬ G.Adj R.w₁ b₁ ∧ ∃ (r₁ : G.Walk R.u₁ R.w₁) (r₂ : G.Walk R.w₁ b₁),
            r₁.IsPath ∧ r₂.IsPath ∧
            (∀ x ∈ r₁.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.u₁ ∨ x = R.w₁) ∧
            (∀ x ∈ r₂.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.w₁ ∨ x = b₁) ∧
            (∀ x ∈ r₁.support, x ∈ r₂.support → x = R.w₁)) ∨
          (¬ G.Adj R.u₁ b₁ ∧ ∃ (r₁ : G.Walk R.w₁ R.u₁) (r₂ : G.Walk R.u₁ b₁),
            r₁.IsPath ∧ r₂.IsPath ∧
            (∀ x ∈ r₁.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.w₁ ∨ x = R.u₁) ∧
            (∀ x ∈ r₂.support, x ∈ R.K₁ ∪ {R.u₁, R.w₁} → x = R.u₁ ∨ x = b₁) ∧
            (∀ x ∈ r₁.support, x ∈ r₂.support → x = R.u₁)) := by
          by_cases hwa : G.Adj R.w₁ b₁
          · let p3c : G.Walk R.w₁ R.u₁ := (R.p₃.copy (hu12'.trans hu23').symm (hw12'.trans hw23').symm).reverse
            have hp3c_i : ∀ x ∈ p3c.support, x = R.u₁ ∨ x = R.w₁ ∨ x ∈ R.K₃ := fun x hx => by
              simp only [p3c, Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hx
              rcases R.hp₃_in x hx with h | h | h
              · exact Or.inl (h.trans (hu12'.trans hu23').symm)
              · exact Or.inr (Or.inl (h.trans (hw12'.trans hw23').symm))
              · exact Or.inr (Or.inr h)
            exact Or.inr ⟨fun hua => hboth ⟨hua, hwa⟩, p3c, r_ua,
              by rw [Walk.isPath_def]; simp only [p3c, Walk.support_reverse, List.nodup_reverse, Walk.support_copy]; exact R.hp₃_path.support_nodup,
              hrua,
              fun x hx hxS => by
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxS
                rcases hp3c_i x hx with h | h | hK3
                · exact Or.inr h
                · exact Or.inl h
                · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK13 h hK3).elim; exact (huK₃' (h ▸ hK3)).elim; exact (hwK₃' (h ▸ hK3)).elim],
              hrua_int,
              fun x hx1 hx2 => by
                rcases (mem_support_append_iff q2' _ x).1 hx2 with hq2 | htail
                · rcases hp3c_i x hx1 with hxu | hxw | hK3 <;> rcases hq2'i x hq2 with hxu2 | hK2
                  · exact hxu
                  · exact (huK₂' (by rw [← hxu]; exact hK2)).elim
                  · exact (huw' (hxu2.symm.trans hxw)).elim
                  · exact (hwK₂' (by rw [← hxw]; exact hK2)).elim
                  · exact (huK₃' (by rw [← hxu2]; exact hK3)).elim
                  · exact (Finset.disjoint_left.1 R.hK23 hK2 hK3).elim
                · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at htail
                  rcases hp3c_i x hx1 with hxu | hxw | hK3 <;> rcases htail with hxb2 | hxz | hxb1
                  · exact (huK₂' (by rw [← hxu, hxb2]; exact R.hK₂_a)).elim
                  · exact (huz' (hxu.symm.trans hxz)).elim
                  · exact (huK₁' (by rw [← hxu, hxb1]; exact R.hK₁_a)).elim
                  · exact (hwK₂' (by rw [← hxw, hxb2]; exact R.hK₂_a)).elim
                  · exact (hwz' (hxw.symm.trans hxz)).elim
                  · exact (hwK₁' (by rw [← hxw, hxb1]; exact R.hK₁_a)).elim
                  · exact (Finset.disjoint_left.1 R.hK23 (mem_of_eq_mem hxb2 R.hK₂_a) hK3).elim
                  · exact (R.hzK₃ (mem_of_eq_mem hxz.symm hK3)).elim
                  · exact (Finset.disjoint_left.1 R.hK13 (mem_of_eq_mem hxb1 R.hK₁_a) hK3).elim⟩
          · let p2c : G.Walk R.u₁ R.w₁ := R.p₂.copy hu12'.symm hw12'.symm
            have hp2c_i : ∀ x ∈ p2c.support, x = R.u₁ ∨ x = R.w₁ ∨ x ∈ R.K₂ := fun x hx => by
              simp only [p2c, Walk.support_copy] at hx
              rcases R.hp₂_in x hx with h | h | h
              · exact Or.inl (h.trans hu12'.symm)
              · exact Or.inr (Or.inl (h.trans hw12'.symm))
              · exact Or.inr (Or.inr h)
            exact Or.inl ⟨hwa, p2c, r_wa,
              by rw [Walk.isPath_def]; simp only [p2c, Walk.support_copy]; exact R.hp₂_path.support_nodup,
              hrwa,
              fun x hx hxS => by
                simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hxS
                rcases hp2c_i x hx with h | h | hK2
                · exact Or.inl h
                · exact Or.inr h
                · rcases hxS with h | h | h <;> [exact (Finset.disjoint_left.1 R.hK12 h hK2).elim; exact (huK₂' (h ▸ hK2)).elim; exact (hwK₂' (h ▸ hK2)).elim],
              hrwa_int,
              fun x hx1 hx2 => by
                rcases (mem_support_append_iff q3' _ x).1 hx2 with hq3 | htail
                · rcases hp2c_i x hx1 with hxu | hxw | hK2 <;> rcases hq3'i x hq3 with hxw2 | hK3
                  · exact (huw' (hxu.symm.trans hxw2)).elim
                  · exact (huK₃' (by rw [← hxu]; exact hK3)).elim
                  · exact hxw
                  · exact (hwK₃' (by rw [← hxw]; exact hK3)).elim
                  · exact (hwK₂' (by rw [← hxw2]; exact hK2)).elim
                  · exact (Finset.disjoint_left.1 R.hK23 hK2 hK3).elim
                · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at htail
                  rcases hp2c_i x hx1 with hxu | hxw | hK2 <;> rcases htail with hxb3 | hxz | hxb1
                  · exact (huK₃' (by rw [← hxu, hxb3]; exact R.hK₃_a)).elim
                  · exact (huz' (hxu.symm.trans hxz)).elim
                  · exact (huK₁' (by rw [← hxu, hxb1]; exact R.hK₁_a)).elim
                  · exact (hwK₃' (by rw [← hxw, hxb3]; exact R.hK₃_a)).elim
                  · exact (hwz' (hxw.symm.trans hxz)).elim
                  · exact (hwK₁' (by rw [← hxw, hxb1]; exact R.hK₁_a)).elim
                  · exact (Finset.disjoint_left.1 R.hK23 hK2 (mem_of_eq_mem hxb3 R.hK₃_a)).elim
                  · exact (R.hzK₂ (mem_of_eq_mem hxz.symm hK2)).elim
                  · exact (Finset.disjoint_left.1 R.hK12 (mem_of_eq_mem hxb1 R.hK₁_a) hK2).elim⟩
        obtain ⟨v, hvK, hgv⟩ := exists_good_in_K_of_d1_nonadj ih.1 huw' huK₁' hwK₁' R.hK₁_a hm2 (by omega) hnsuw hf1 hbr
        exact Finset.card_pos.2 ⟨v, Finset.mem_inter.2 ⟨(mem_goodSet G v).2 hgv, Finset.mem_of_mem_erase hvK⟩⟩
  -- Reusable overlap helpers for `Fᵢ` and `Kⱼ`!
  have h4_plus_4 : ∀ (Ki Kj : Finset V), Disjoint Ki Kj →
      4 ≤ (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})).card →
      4 ≤ (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})).card → 5 ≤ (goodSet G).card :=
    fun Ki Kj hKij h4i h4j => by
      have hsub : (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})) ∩ (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})) ⊆ {W.u₁, W.w₁} := fun x hx => by
        have h1 := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).2
        have h2 := (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
        simp only [Finset.mem_union] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact (Finset.disjoint_left.1 hKij h1 h2).elim
        · exact h2
        · exact h1
        · exact h1
      have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      have hu := Finset.card_union_add_card_inter (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})) (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁}))
      have hleG : (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁}) ∪ goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})).card ≤ (goodSet G).card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
      omega
  have hdisj_add : ∀ {Ki Kj : Finset V} {p q : ℕ}, Disjoint Ki Kj →
      p ≤ (goodSet G ∩ Ki).card → q ≤ (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})).card →
      W.u₁ ∉ Ki → W.w₁ ∉ Ki → p + q ≤ (goodSet G).card :=
    fun {Ki Kj p q} hKij hp hq huKi hwKi => by
      have hd : Disjoint (goodSet G ∩ Ki) (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => by
          have h1 := (Finset.mem_inter.1 hx1).2
          have h2 := (Finset.mem_inter.1 hx2).2
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with h2 | rfl | rfl
          · exact Finset.disjoint_left.1 hKij h1 h2
          · exact huKi h1
          · exact hwKi h1
      calc p + q ≤ (goodSet G ∩ Ki).card + (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})).card := by omega
        _ = ((goodSet G ∩ Ki) ∪ (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁}))).card := (Finset.card_union_of_disjoint hd).symm
        _ ≤ (goodSet G).card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hdisj_K : ∀ {Ki Kj : Finset V} {p q : ℕ}, Disjoint Ki Kj →
      p ≤ (goodSet G ∩ Ki).card → q ≤ (goodSet G ∩ Kj).card → p + q ≤ (goodSet G).card :=
    fun {Ki Kj p q} hKij hp hq => by
      have hd : Disjoint (goodSet G ∩ Ki) (goodSet G ∩ Kj) :=
        Finset.disjoint_left.2 fun x hx1 hx2 =>
          Finset.disjoint_left.1 hKij (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2
      calc p + q ≤ (goodSet G ∩ Ki).card + (goodSet G ∩ Kj).card := by omega
        _ = ((goodSet G ∩ Ki) ∪ (goodSet G ∩ Kj)).card := (Finset.card_union_of_disjoint hd).symm
        _ ≤ (goodSet G).card := Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have h4_plus_1 : ∀ {Ki Kj : Finset V}, Disjoint Ki Kj → W.u₁ ∉ Kj → W.w₁ ∉ Kj →
      4 ≤ (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})).card → 1 ≤ (goodSet G ∩ Kj).card → 5 ≤ (goodSet G).card :=
    fun hKij huKj hwKj h4 h1 => by
      have := hdisj_add hKij.symm h1 h4 huKj hwKj; omega
  have hzn2 : G.neighborFinset z = {a₂, a₃, a₁} := by rw [hz_n]; ext x; simp; tauto
  have hzn3 : G.neighborFinset z = {a₃, a₁, a₂} := by rw [hz_n]; ext x; simp; tauto
  -- Normalize `F` sets for rotated decompositions.
  have hF2_eq : W.rot.K₁ ∪ {W.rot.u₁, W.rot.w₁} = F₂ := by simp [WMDecompG.rot, F₂, hu12, hw12]
  have hF3_eq : W.rot.rot.K₁ ∪ {W.rot.rot.u₁, W.rot.rot.w₁} = F₃ := by simp [WMDecompG.rot, F₃, hu12, hu23, hw12, hw23]
  have hF2_r2 : W.rot.K₂ ∪ {W.rot.u₁, W.rot.w₁} = F₃ := by simp [WMDecompG.rot, F₃, hu12, hw12]
  have hF2_r3 : W.rot.K₃ ∪ {W.rot.u₁, W.rot.w₁} = F₁ := by simp [WMDecompG.rot, F₁, hu12, hw12]
  have hF3_r2 : W.rot.rot.K₂ ∪ {W.rot.rot.u₁, W.rot.rot.w₁} = F₁ := by simp [WMDecompG.rot, F₁, hu12, hu23, hw12, hw23]
  have hF3_r3 : W.rot.rot.K₃ ∪ {W.rot.rot.u₁, W.rot.rot.w₁} = F₂ := by simp [WMDecompG.rot, F₂, hu12, hu23, hw12, hw23]
  by_cases hs : G.Adj W.u₁ W.w₁
  · -- `s₀ = 1`: `d₁ + d₂ + d₃ = 0` (`e=2n-2`) or `-1` (`e=2n-1`).
    have hsum1 : d₁ + d₂ + d₃ ≤ 0 := by
      have hs1 : s₀ = 1 := by simp [s₀, hs]
      rw [hs1] at hd_sum; split_ifs at hd_sum <;> omega
    have hq1 : d₁ = 0 → 4 ≤ (goodSet G ∩ F₁).card ∨ 1 ≤ (goodSet G ∩ W.K₁).card := fun h =>
      hbranch_d0_s1 W hz_n h12 h13 h23 hB1 hB2 hs (by dsimp only [d₁, F₁] at h; omega)
    have hq2 : d₂ = 0 → 4 ≤ (goodSet G ∩ F₂).card ∨ 1 ≤ (goodSet G ∩ W.K₂).card := fun h => by
      have hres := hbranch_d0_s1 W.rot hzn2 h23 h12.symm h13.symm hB1 hB2
        (by show G.Adj W.u₂ W.w₂; rwa [← hu12, ← hw12])
        (by rw [hF2_eq]; dsimp only [WMDecompG.rot, d₂, F₂] at h ⊢; omega)
      rw [hF2_eq] at hres; exact hres
    have hq3 : d₃ = 0 → 4 ≤ (goodSet G ∩ F₃).card ∨ 1 ≤ (goodSet G ∩ W.K₃).card := fun h => by
      have hres := hbranch_d0_s1 W.rot.rot hzn3 h13.symm h23.symm h12 hB1 hB2
        (by show G.Adj W.u₃ W.w₃; rwa [← hu23, ← hu12, ← hw23, ← hw12])
        (by rw [hF3_eq]; dsimp only [WMDecompG.rot, d₃, F₃] at h ⊢; omega)
      rw [hF3_eq] at hres; exact hres
    have hd_neg : ∀ {Ki Kj : Finset V}, Disjoint Ki Kj → W.u₁ ∉ Ki → W.w₁ ∉ Ki → W.u₁ ∉ Kj → W.w₁ ∉ Kj →
        Ki.card + 2 < n → 2 * Ki.card + 2 ≤ (edgesIn G (Ki ∪ {W.u₁, W.w₁})).card →
        (4 ≤ (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})).card ∨ 1 ≤ (goodSet G ∩ Kj).card) →
        5 ≤ (goodSet G).card := fun hKij huKi hwKi huKj hwKj hlti hdi hgj => by
      have h4i := four_good_of_dense_branch ih.1 huw huKi hwKi hlti hdi
      rcases hgj with h4j | h1j
      · exact h4_plus_4 _ _ hKij h4i h4j
      · exact h4_plus_1 hKij huKj hwKj h4i h1j
    have hq_le0_1 : d₁ ≤ 0 → 4 ≤ (goodSet G ∩ F₁).card ∨ 1 ≤ (goodSet G ∩ W.K₁).card := fun hi => by
      by_cases h0 : d₁ = 0; · exact hq1 h0
      exact Or.inl (four_good_of_dense_branch ih.1 huw huK₁ hwK₁ hlt1 (by dsimp only [d₁, F₁] at hi h0; omega))
    have hq_le0_2 : d₂ ≤ 0 → 4 ≤ (goodSet G ∩ F₂).card ∨ 1 ≤ (goodSet G ∩ W.K₂).card := fun hi => by
      by_cases h0 : d₂ = 0; · exact hq2 h0
      exact Or.inl (four_good_of_dense_branch ih.1 huw huK₂ hwK₂ hlt2 (by dsimp only [d₂, F₂] at hi h0; omega))
    have hq_le0_3 : d₃ ≤ 0 → 4 ≤ (goodSet G ∩ F₃).card ∨ 1 ≤ (goodSet G ∩ W.K₃).card := fun hi => by
      by_cases h0 : d₃ = 0; · exact hq3 h0
      exact Or.inl (four_good_of_dense_branch ih.1 huw huK₃ hwK₃ hlt3 (by dsimp only [d₃, F₃] at hi h0; omega))
    by_cases h1n : d₁ = -1
    · by_cases h2n : d₂ ≤ 0
      · exact hd_neg W.hK12 huK₁ hwK₁ huK₂ hwK₂ hlt1 (by dsimp only [d₁, F₁] at h1n; omega) (hq_le0_2 h2n)
      · exact hd_neg W.hK13 huK₁ hwK₁ huK₃ hwK₃ hlt1 (by dsimp only [d₁, F₁] at h1n; omega) (hq_le0_3 (by omega))
    by_cases h2n : d₂ = -1
    · by_cases h1z : d₁ ≤ 0
      · exact hd_neg W.hK12.symm huK₂ hwK₂ huK₁ hwK₁ hlt2 (by dsimp only [d₂, F₂] at h2n; omega) (hq_le0_1 h1z)
      · exact hd_neg W.hK23 huK₂ hwK₂ huK₃ hwK₃ hlt2 (by dsimp only [d₂, F₂] at h2n; omega) (hq_le0_3 (by omega))
    by_cases h3n : d₃ = -1
    · by_cases h1z : d₁ ≤ 0
      · exact hd_neg W.hK13.symm huK₃ hwK₃ huK₁ hwK₁ hlt3 (by dsimp only [d₃, F₃] at h3n; omega) (hq_le0_1 h1z)
      · exact hd_neg W.hK23.symm huK₃ hwK₃ huK₂ hwK₂ hlt3 (by dsimp only [d₃, F₃] at h3n; omega) (hq_le0_2 (by omega))
    -- All `dᵢ = 0`!
    have hd1z : d₁ = 0 := by omega
    have hd2z : d₂ = 0 := by omega
    have hd3z : d₃ = 0 := by omega
    rcases hq1 hd1z with h41 | h11
    · rcases hq2 hd2z with h42 | h12'
      · exact h4_plus_4 _ _ W.hK12 h41 h42
      · exact h4_plus_1 W.hK12 huK₂ hwK₂ h41 h12'
    rcases hq2 hd2z with h42 | h12'
    · exact h4_plus_1 W.hK12.symm huK₁ hwK₁ h42 h11
    rcases hq3 hd3z with h43 | h13'
    · exact h4_plus_1 W.hK13.symm huK₁ hwK₁ h43 h11
    have hgu : IsGoodVertex G W.u₁ := hgood_u_s1 W hz_n h12 h13 h23 hB1 hB2 hs
    have hgw : IsGoodVertex G W.w₁ := hgood_u_s1 W.swap hz_n h12 h13 h23 hB2 hB1 hs.symm
    have h2uw : 2 ≤ (goodSet G ∩ {W.u₁, W.w₁}).card := by
      have hsub : ({W.u₁, W.w₁} : Finset V) ⊆ goodSet G ∩ {W.u₁, W.w₁} := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Finset.mem_inter.2 ⟨(mem_goodSet G _).2 (by assumption), by simp⟩
      calc 2 = ({W.u₁, W.w₁} : Finset V).card := (Finset.card_pair huw).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hdisj_uw_K1 : Disjoint (goodSet G ∩ {W.u₁, W.w₁}) (goodSet G ∩ W.K₁) :=
      Finset.disjoint_left.2 fun x hx1 hx2 => by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1.2 with rfl | rfl <;> [exact huK₁ hx2.2; exact hwK₁ hx2.2]
    have hdisj_all2 : Disjoint ((goodSet G ∩ {W.u₁, W.w₁}) ∪ (goodSet G ∩ W.K₁)) (goodSet G ∩ W.K₂) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_left.2 fun x hx1 hx2 => by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1.2 with rfl | rfl <;> [exact huK₂ hx2.2; exact hwK₂ hx2.2],
        Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 W.hK12 (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩
    have hdisj_all3 : Disjoint ((goodSet G ∩ {W.u₁, W.w₁}) ∪ (goodSet G ∩ W.K₁) ∪ (goodSet G ∩ W.K₂)) (goodSet G ∩ W.K₃) :=
      Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_left.2 ⟨Finset.disjoint_left.2 fun x hx1 hx2 => by
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
        rcases hx1.2 with rfl | rfl <;> [exact huK₃ hx2.2; exact hwK₃ hx2.2],
        Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 W.hK13 (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩,
        Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 W.hK23 (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩
    have hle : ((goodSet G ∩ {W.u₁, W.w₁}) ∪ (goodSet G ∩ W.K₁) ∪ (goodSet G ∩ W.K₂) ∪ (goodSet G ∩ W.K₃)).card ≤ (goodSet G).card :=
      Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset
        Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left) Finset.inter_subset_left)
    rw [Finset.card_union_of_disjoint hdisj_all3, Finset.card_union_of_disjoint hdisj_all2,
        Finset.card_union_of_disjoint hdisj_uw_K1] at hle
    omega
  · -- `s₀ = 0`: `d₁ + d₂ + d₃ = 2` (`e=2n-2`) or `1` (`e=2n-1`).
    have hsum0 : d₁ + d₂ + d₃ = 2 ∨ d₁ + d₂ + d₃ = 1 := by
      simp [s₀, hs] at hd_sum; split_ifs at hd_sum <;> omega
    have hq0_1 : d₁ = 0 → 4 ≤ (goodSet G ∩ F₁).card ∨ (2 ≤ (goodSet G ∩ W.K₁).card ∧ 3 ≤ (goodSet G ∩ F₁).card) :=
      fun h => (hbranch_s0 W hz_n h12 h13 h23 hB1 hB2 hs).1 (by dsimp only [d₁, F₁] at h; omega)
    have hq0_2 : d₂ = 0 → 4 ≤ (goodSet G ∩ F₂).card ∨ (2 ≤ (goodSet G ∩ W.K₂).card ∧ 3 ≤ (goodSet G ∩ F₂).card) :=
      fun h => by
        have hres := (hbranch_s0 W.rot hzn2 h23 h12.symm h13.symm hB1 hB2
          (by show ¬ G.Adj W.u₂ W.w₂; rwa [← hu12, ← hw12])).1
          (by rw [hF2_eq]; dsimp only [WMDecompG.rot, d₂, F₂] at h ⊢; omega)
        rw [hF2_eq] at hres; exact hres
    have hq0_3 : d₃ = 0 → 4 ≤ (goodSet G ∩ F₃).card ∨ (2 ≤ (goodSet G ∩ W.K₃).card ∧ 3 ≤ (goodSet G ∩ F₃).card) :=
      fun h => by
        have hres := (hbranch_s0 W.rot.rot hzn3 h13.symm h23.symm h12 hB1 hB2
          (by show ¬ G.Adj W.u₃ W.w₃; rwa [← hu23, ← hu12, ← hw23, ← hw12])).1
          (by rw [hF3_eq]; dsimp only [WMDecompG.rot, d₃, F₃] at h ⊢; omega)
        rw [hF3_eq] at hres; exact hres
    have hq1_1 : d₁ = 1 → (d₂ ≤ 0 ∨ d₃ ≤ 0) →
        5 ≤ (goodSet G).card ∨ 1 ≤ (goodSet G ∩ W.K₁).card := fun h hd23 =>
      (hbranch_s0 W hz_n h12 h13 h23 hB1 hB2 hs).2 (by dsimp only [d₁, F₁] at h; omega)
        (hd23.imp (fun h2 => by dsimp only [d₂, F₂] at h2; omega) (fun h3' => by dsimp only [d₃, F₃] at h3'; omega))
    have hq1_2 : d₂ = 1 → (d₃ ≤ 0 ∨ d₁ ≤ 0) →
        5 ≤ (goodSet G).card ∨ 1 ≤ (goodSet G ∩ W.K₂).card := fun h hd31 =>
      (hbranch_s0 W.rot hzn2 h23 h12.symm h13.symm hB1 hB2
        (by show ¬ G.Adj W.u₂ W.w₂; rwa [← hu12, ← hw12])).2
        (by rw [hF2_eq]; dsimp only [WMDecompG.rot, d₂, F₂] at h ⊢; omega)
        (hd31.imp (fun h3' => by rw [hF2_r2]; dsimp only [WMDecompG.rot, d₃, F₃] at h3' ⊢; omega)
                  (fun h1' => by rw [hF2_r3]; dsimp only [WMDecompG.rot, d₁, F₁] at h1' ⊢; omega))
    have hq1_3 : d₃ = 1 → (d₁ ≤ 0 ∨ d₂ ≤ 0) →
        5 ≤ (goodSet G).card ∨ 1 ≤ (goodSet G ∩ W.K₃).card := fun h hd12 =>
      (hbranch_s0 W.rot.rot hzn3 h13.symm h23.symm h12 hB1 hB2
        (by show ¬ G.Adj W.u₃ W.w₃; rwa [← hu23, ← hu12, ← hw23, ← hw12])).2
        (by rw [hF3_eq]; dsimp only [WMDecompG.rot, d₃, F₃] at h ⊢; omega)
        (hd12.imp (fun h1' => by rw [hF3_r2]; dsimp only [WMDecompG.rot, d₁, F₁] at h1' ⊢; omega)
                  (fun h2' => by rw [hF3_r3]; dsimp only [WMDecompG.rot, d₂, F₂] at h2' ⊢; omega))
    -- Two `dᵢ = 0` immediately win via `Kᵢ(2) + Fⱼ(3) = 5`!
    have hpair00' : ∀ {Ki Kj : Finset V}, Disjoint Ki Kj → W.u₁ ∉ Ki → W.w₁ ∉ Ki → W.u₁ ∉ Kj → W.w₁ ∉ Kj →
        (4 ≤ (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})).card ∨ (2 ≤ (goodSet G ∩ Ki).card ∧ 3 ≤ (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})).card)) →
        (4 ≤ (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})).card ∨ (2 ≤ (goodSet G ∩ Kj).card ∧ 3 ≤ (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})).card)) →
        5 ≤ (goodSet G).card := fun hKij huKi hwKi huKj hwKj hgi hgj => by
      rcases hgi with h4i | ⟨h2i, _⟩ <;> rcases hgj with h4j | ⟨h2j, h3j⟩
      · exact h4_plus_4 _ _ hKij h4i h4j
      · have := hdisj_add hKij.symm h2j h4i huKj hwKj; omega
      · have := hdisj_add hKij h2i h4j huKi hwKi; omega
      · have := hdisj_add hKij h2i h3j huKi hwKi; omega
    -- `(0, 1, 1)` wins via `F₁(3) + K₂(1) + K₃(1) = 5` (or `5` directly)!
    have htriple011 : ∀ {Ki Kj Kk : Finset V},
        Disjoint Ki Kj → Disjoint Ki Kk → Disjoint Kj Kk →
        W.u₁ ∉ Ki → W.w₁ ∉ Ki → W.u₁ ∉ Kj → W.w₁ ∉ Kj → W.u₁ ∉ Kk → W.w₁ ∉ Kk →
        (4 ≤ (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})).card ∨ (2 ≤ (goodSet G ∩ Ki).card ∧ 3 ≤ (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})).card)) →
        (5 ≤ (goodSet G).card ∨ 1 ≤ (goodSet G ∩ Kj).card) →
        (5 ≤ (goodSet G).card ∨ 1 ≤ (goodSet G ∩ Kk).card) →
        5 ≤ (goodSet G).card := by
      intro Ki Kj Kk hKij hKik hKjk _ _ huKj hwKj huKk hwKk hgi hgj hgk
      rcases hgj with h5 | h1j; · exact h5
      rcases hgk with h5 | h1k; · exact h5
      rcases hgi with h4i | ⟨_, h3i⟩
      · exact h4_plus_1 hKij huKj hwKj h4i h1j
      · have hd1 : Disjoint (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})) (goodSet G ∩ Kj) :=
          Finset.disjoint_left.2 fun x hx1 hx2 => by
            have h1 := (Finset.mem_inter.1 hx1).2; have h2 := (Finset.mem_inter.1 hx2).2
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h1 | rfl | rfl <;> [exact Finset.disjoint_left.1 hKij h1 h2; exact huKj h2; exact hwKj h2]
        have hd2 : Disjoint ((goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})) ∪ (goodSet G ∩ Kj)) (goodSet G ∩ Kk) :=
          Finset.disjoint_union_left.2 ⟨Finset.disjoint_left.2 fun x hx1 hx2 => by
            have h1 := (Finset.mem_inter.1 hx1).2; have h2 := (Finset.mem_inter.1 hx2).2
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h1
            rcases h1 with h1 | rfl | rfl <;> [exact Finset.disjoint_left.1 hKik h1 h2; exact huKk h2; exact hwKk h2],
            Finset.disjoint_left.2 fun x hx1 hx2 => Finset.disjoint_left.1 hKjk (Finset.mem_inter.1 hx1).2 (Finset.mem_inter.1 hx2).2⟩
        have hle : ((goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})) ∪ (goodSet G ∩ Kj) ∪ (goodSet G ∩ Kk)).card ≤ (goodSet G).card :=
          Finset.card_le_card (Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left)
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1] at hle
        omega
    -- Handle any `dᵢ = -1` first!
    have h4_of_neg : ∀ {Ki : Finset V}, W.u₁ ∉ Ki → W.w₁ ∉ Ki → Ki.card + 2 < n →
        2 * Ki.card + 2 ≤ (edgesIn G (Ki ∪ {W.u₁, W.w₁})).card →
        4 ≤ (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})).card :=
      fun huKi hwKi hlti hdi => four_good_of_dense_branch (G := G) ih.1 huw huKi hwKi hlti hdi
    have hneg_step : ∀ {di dj dk : ℤ} {Ki Kj Kk : Finset V},
        Disjoint Ki Kj → Disjoint Ki Kk →
        W.u₁ ∉ Kj → W.w₁ ∉ Kj → W.u₁ ∉ Kk → W.w₁ ∉ Kk →
        di = -1 → -1 ≤ dj → -1 ≤ dk → di + dj + dk ≤ 2 →
        4 ≤ (goodSet G ∩ (Ki ∪ {W.u₁, W.w₁})).card →
        (dj = -1 → 4 ≤ (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})).card) →
        (dk = -1 → 4 ≤ (goodSet G ∩ (Kk ∪ {W.u₁, W.w₁})).card) →
        (dj = 0 → 4 ≤ (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})).card ∨ (2 ≤ (goodSet G ∩ Kj).card ∧ 3 ≤ (goodSet G ∩ (Kj ∪ {W.u₁, W.w₁})).card)) →
        (dk = 0 → 4 ≤ (goodSet G ∩ (Kk ∪ {W.u₁, W.w₁})).card ∨ (2 ≤ (goodSet G ∩ Kk).card ∧ 3 ≤ (goodSet G ∩ (Kk ∪ {W.u₁, W.w₁})).card)) →
        (dj = 1 → (dk ≤ 0 ∨ di ≤ 0) → 5 ≤ (goodSet G).card ∨ 1 ≤ (goodSet G ∩ Kj).card) →
        (dk = 1 → (di ≤ 0 ∨ dj ≤ 0) → 5 ≤ (goodSet G).card ∨ 1 ≤ (goodSet G ∩ Kk).card) →
        5 ≤ (goodSet G).card := by
      intro di dj dk Ki Kj Kk hKij hKik huKj hwKj huKk hwKk hdi hdj hdk hsum h4i hnj hnk hzj hzk hoj hok
      by_cases hjn : dj = -1
      · exact h4_plus_4 _ _ hKij h4i (hnj hjn)
      by_cases hkn : dk = -1
      · exact h4_plus_4 _ _ hKik h4i (hnk hkn)
      by_cases hjz : dj = 0
      · rcases hzj hjz with h4j | ⟨h2j, _⟩
        · exact h4_plus_4 _ _ hKij h4i h4j
        · have := hdisj_add hKij.symm h2j h4i huKj hwKj; omega
      by_cases hkz : dk = 0
      · rcases hzk hkz with h4k | ⟨h2k, _⟩
        · exact h4_plus_4 _ _ hKik h4i h4k
        · have := hdisj_add hKik.symm h2k h4i huKk hwKk; omega
      by_cases hjo : dj = 1
      · rcases hoj hjo (Or.inr (by omega)) with h5 | h1j
        · exact h5
        · exact h4_plus_1 hKij huKj hwKj h4i h1j
      · rcases hok (by omega) (Or.inl (by omega)) with h5 | h1k
        · exact h5
        · exact h4_plus_1 hKik huKk hwKk h4i h1k
    have hn1 : d₁ = -1 → 4 ≤ (goodSet G ∩ F₁).card := fun h => h4_of_neg huK₁ hwK₁ hlt1 (by dsimp only [d₁, F₁] at h; omega)
    have hn2 : d₂ = -1 → 4 ≤ (goodSet G ∩ F₂).card := fun h => h4_of_neg huK₂ hwK₂ hlt2 (by dsimp only [d₂, F₂] at h; omega)
    have hn3 : d₃ = -1 → 4 ≤ (goodSet G ∩ F₃).card := fun h => h4_of_neg huK₃ hwK₃ hlt3 (by dsimp only [d₃, F₃] at h; omega)
    have h1ge : -1 ≤ d₁ := by omega
    have h2ge : -1 ≤ d₂ := by omega
    have h3ge : -1 ≤ d₃ := by omega
    have hsum_le : d₁ + d₂ + d₃ ≤ 2 := by rcases hsum0 with h | h <;> omega
    by_cases h1n : d₁ = -1
    · exact hneg_step (di := d₁) (dj := d₂) (dk := d₃) W.hK12 W.hK13 huK₂ hwK₂ huK₃ hwK₃ h1n h2ge h3ge hsum_le
        (hn1 h1n) hn2 hn3 hq0_2 hq0_3 hq1_2 hq1_3
    by_cases h2n : d₂ = -1
    · exact hneg_step (di := d₂) (dj := d₃) (dk := d₁) W.hK23 W.hK12.symm huK₃ hwK₃ huK₁ hwK₁ h2n h3ge h1ge (by linarith)
        (hn2 h2n) hn3 hn1 hq0_3 hq0_1 hq1_3 hq1_1
    by_cases h3n : d₃ = -1
    · exact hneg_step (di := d₃) (dj := d₁) (dk := d₂) W.hK13.symm W.hK23.symm huK₁ hwK₁ huK₂ hwK₂ h3n h1ge h2ge (by linarith)
        (hn3 h3n) hn1 hn2 hq0_1 hq0_2 hq1_1 hq1_2
    -- All `d₁, d₂, d₃ ≥ 0` and sum is `1` or `2`: either two zeros or `(0, 1, 1)`!
    by_cases h12z : d₁ = 0 ∧ d₂ = 0
    · exact hpair00' W.hK12 huK₁ hwK₁ huK₂ hwK₂ (hq0_1 h12z.1) (hq0_2 h12z.2)
    by_cases h13z : d₁ = 0 ∧ d₃ = 0
    · exact hpair00' W.hK13 huK₁ hwK₁ huK₃ hwK₃ (hq0_1 h13z.1) (hq0_3 h13z.2)
    by_cases h23z : d₂ = 0 ∧ d₃ = 0
    · exact hpair00' W.hK23 huK₂ hwK₂ huK₃ hwK₃ (hq0_2 h23z.1) (hq0_3 h23z.2)
    by_cases h1z : d₁ = 0
    · exact htriple011 W.hK12 W.hK13 W.hK23 huK₁ hwK₁ huK₂ hwK₂ huK₃ hwK₃
        (hq0_1 h1z) (hq1_2 (by omega) (Or.inr (by omega))) (hq1_3 (by omega) (Or.inl (by omega)))
    by_cases h2z : d₂ = 0
    · exact htriple011 W.hK23 W.hK12.symm W.hK13.symm huK₂ hwK₂ huK₃ hwK₃ huK₁ hwK₁
        (hq0_2 h2z) (hq1_3 (by omega) (Or.inr (by omega))) (hq1_1 (by omega) (Or.inl (by omega)))
    · exact htriple011 W.hK13.symm W.hK23.symm W.hK12 huK₃ hwK₃ huK₁ hwK₁ huK₂ hwK₂
        (hq0_3 (by omega)) (hq1_1 (by omega) (Or.inr (by omega))) (hq1_2 (by omega) (Or.inl (by omega)))

end Erdos916Proofs
