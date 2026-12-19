/-
Copyright 2026 Tyler Wildberger.
Released under Apache 20 license as described in the file LICENSE.
-/
module

public import Erdos916Proofs.WatkinsMesner

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lifting, Degree, and Structural Lemmas for Thomassen's Theorem

Reusable building blocks for `Erdos916Proofs/MainProof.lean` (zero `sorry`s):
* Induce & `goodSet` helpers (`isGoodVertex_of_induce_finset`, `card_goodSet_induce_le_inter`).
* Degree bounds for 3-connected graphs (`three_le_degree_of_isThreeConnected`,
  `three_le_card_erase_of_isThreeConnected`, `exists_deg_eq_three_outside_K4`).
* Base case `n = 5` (`card_goodSet_eq_five_of_card_eq_five`).
* Cut-vertex edge bound & 2-connectivity criterion (`dense_piece_of_not_isTwoConnected`).
* Lifting lemmas (`isGoodVertex_replace_two_edges_share`, `isGoodVertex_of_add_apex_hit`).
* Menger-based branch path lemmas (`path_in_branch_hitting_neighbor`,
  `path_avoiding_a_of_two_connected_Fi`, `two_paths_from_D_to_B1`).
-/

@[expose] public section

open SimpleGraph

namespace Erdos916Proofs

variable {V W : Type*}

/-! ### Induce & Good-Set Helpers -/

/-- Lift a good vertex from `G.induce (S : Set V)` to `G`, using `Finset` membership. -/
lemma isGoodVertex_of_induce_finset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {v : V} (hv : v ∈ S)
    (hg : IsGoodVertex (G.induce (S : Set V)) ⟨v, hv⟩) :
    IsGoodVertex G v :=
  isGoodVertex_of_induce hg

/-- Cardinality of `goodSet` in an induced subgraph transfers to `goodSet G ∩ S`. -/
lemma card_goodSet_induce_le_inter [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} [DecidableRel G.Adj] :
    (goodSet (G.induce (S : Set V))).card ≤ (goodSet G ∩ S).card := by
  classical
  have hsub : (goodSet (G.induce (S : Set V))).image Subtype.val ⊆ goodSet G ∩ S := by
    intro v hv
    rcases Finset.mem_image.1 hv with ⟨⟨x, hx⟩, hgx, rfl⟩
    exact Finset.mem_inter.2 ⟨(mem_goodSet G x).2 (isGoodVertex_of_induce ((mem_goodSet _ _).1 hgx)), hx⟩
  calc (goodSet (G.induce (S : Set V))).card
      = ((goodSet (G.induce (S : Set V))).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (goodSet G ∩ S).card := Finset.card_le_card hsub

/-- Every vertex of a 3-connected graph has degree at least 3. -/
lemma three_le_degree_of_isThreeConnected [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : IsThreeConnected G) (v : V) :
    3 ≤ G.degree v := by
  by_contra hlt
  have hle : (G.neighborFinset v).card ≤ 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; omega
  obtain ⟨p, q, hsub, hpv, hqv⟩ :
      ∃ p q : V, G.neighborFinset v ⊆ {p, q} ∧ p ≠ v ∧ q ≠ v := by
    have hcard4 : 4 ≤ Fintype.card V := h3.1
    have hother : ∀ x : V, ∃ y : V, y ≠ v ∧ y ≠ x := fun x => by
      have : ((Finset.univ.erase v).erase x).Nonempty := Finset.card_pos.1 (by
        by_cases hxv : x = v
        · subst hxv; simp [Finset.card_erase_of_mem]; omega
        · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hxv, Finset.mem_univ x⟩),
              Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega)
      rcases this with ⟨y, hy⟩
      exact ⟨y, (Finset.mem_erase.1 (Finset.mem_erase.1 hy).2).1, (Finset.mem_erase.1 hy).1⟩
    have hcard : (G.neighborFinset v).card = 0 ∨ (G.neighborFinset v).card = 1 ∨
        (G.neighborFinset v).card = 2 := by omega
    rcases hcard with h0 | h1 | h2
    · obtain ⟨p, hpv, _⟩ := hother v
      exact ⟨p, p, by rw [Finset.card_eq_zero.1 h0]; simp, hpv, hpv⟩
    · rcases Finset.card_eq_one.1 h1 with ⟨p, hp⟩
      have hpv : p ≠ v := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v p).1 (hp.symm ▸ by simp))).symm
      exact ⟨p, p, by simp [hp], hpv, hpv⟩
    · rcases Finset.card_eq_two.1 h2 with ⟨p, q, _, hpq⟩
      have hpv : p ≠ v := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v p).1 (hpq.symm ▸ by simp))).symm
      have hqv : q ≠ v := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v q).1 (hpq.symm ▸ by simp))).symm
      exact ⟨p, q, by simp [hpq], hpv, hqv⟩
  have hrem : (Finset.univ.erase v \ {p, q}).Nonempty := by
    apply Finset.card_pos.1
    have h1 : (Finset.univ.erase v).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have h2 : ({p, q} : Finset V).card ≤ 2 := Finset.card_le_two
    have h3' := Finset.card_sdiff_add_card_inter (Finset.univ.erase v) ({p, q} : Finset V)
    have h4 : (Finset.univ.erase v ∩ {p, q}).card ≤ ({p, q} : Finset V).card :=
      Finset.card_le_card Finset.inter_subset_right
    have := h3.1
    omega
  rcases hrem with ⟨w, hw⟩
  have hw_v : w ≠ v := (Finset.mem_erase.1 (Finset.mem_sdiff.1 hw).1).1
  have hw_pq : w ∉ ({p, q} : Finset V) := (Finset.mem_sdiff.1 hw).2
  have hv_pq : v ∉ ({p, q} : Finset V) := by simp [hpv.symm, hqv.symm]
  have hpath := (h3.2 p q).2 v (by simpa [Set.mem_compl_iff] using hv_pq)
    w (by simpa [Set.mem_compl_iff] using hw_pq)
  rcases hpath with ⟨pw, _, hpwS⟩
  cases pw with
  | nil => exact hw_v rfl
  | @cons _ y _ hvy _ =>
    have hy_pq : y ∈ ({p, q} : Finset V) := hsub ((SimpleGraph.mem_neighborFinset G v y).2 hvy)
    have hy_in : y ∈ ({p, q}ᶜ : Set V) := hpwS y (by simp)
    simp at hy_pq hy_in
    exact hy_pq.elim hy_in.1 hy_in.2

/-- Extract the 3 distinct neighbors of a degree-3 vertex `v`. -/
lemma three_neighbors_of_degree_eq_three [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (hv : G.degree v = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ v ≠ a ∧ v ≠ b ∧ v ≠ c ∧
      G.neighborFinset v = {a, b, c} := by
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hv]
  rcases Finset.card_eq_three.1 hcard with ⟨a, b, c, hab, hac, hbc, hEq⟩
  have ha : G.Adj v a := (SimpleGraph.mem_neighborFinset G v a).1 (hEq.symm ▸ by simp)
  have hb : G.Adj v b := (SimpleGraph.mem_neighborFinset G v b).1 (hEq.symm ▸ by simp)
  have hc : G.Adj v c := (SimpleGraph.mem_neighborFinset G v c).1 (hEq.symm ▸ by simp)
  exact ⟨a, b, c, hab, hac, hbc, G.ne_of_adj ha, G.ne_of_adj hb, G.ne_of_adj hc, hEq⟩

/-- In a 3-connected graph with `e = 2n - 2` containing a `K_4` on `{z, a, b, c}` (`deg z = 3`),
`n ≥ 7` and there exists a vertex `y ∈ V \ {z, a, b, c}` of degree 3. -/
lemma exists_deg_eq_three_outside_K4 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h3 : IsThreeConnected G) (hn : 5 ≤ Fintype.card V)
    (he : G.edgeFinset.card = 2 * Fintype.card V - 2)
    {z a b c : V} (hz_deg : G.degree z = 3)
    (hz_n : G.neighborFinset z = {a, b, c})
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c)
    (he_ab : G.Adj a b) (he_ac : G.Adj a c) (he_bc : G.Adj b c) :
    7 ≤ Fintype.card V ∧ ∃ y ∈ Finset.univ \ ({z, a, b, c} : Finset V), G.degree y = 3 := by
  let K : Finset V := {z, a, b, c}
  let R : Finset V := Finset.univ \ K
  have hK_card : K.card = 4 := by
    simp [K, hza, hzb, hzc, hab, hac, hbc]
  have hR_card : R.card = Fintype.card V - 4 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hK_card]
  have hR_ne : R.Nonempty := Finset.card_pos.1 (by omega)
  have hdeg_ge : ∀ v : V, 3 ≤ G.degree v := three_le_degree_of_isThreeConnected h3
  have ha_in : G.degree a ≥ 3 := hdeg_ge a
  -- Count edges leaving `K` to `R`: must be `≥ 3` because `G` is 3-connected (Wait: `{a, b, c}` has size 3,
  -- and each `x ∈ {a, b, c}` has `deg_G(x) = 3 + |N(x) ∩ R|`, so `∑_{x ∈ K} deg x = 12 + e(K, R)`!).
  have hsum_deg_K : ∑ x ∈ K, G.degree x = 12 + ∑ x ∈ ({a, b, c} : Finset V), (G.neighborFinset x ∩ R).card := by
    have hK_eq : K = insert z {a, b, c} := rfl
    rw [hK_eq, Finset.sum_insert (by simp [hza, hzb, hzc]), hz_deg]
    have hdeg_x : ∀ x ∈ ({a, b, c} : Finset V), G.degree x = 3 + (G.neighborFinset x ∩ R).card := by
      intro x hx
      have hx_in : (G.neighborFinset x ∩ K) = K.erase x := by
        ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
        constructor
        · rintro ⟨hw, hK'⟩; exact ⟨(G.ne_of_adj hw).symm, hK'⟩
        · rintro ⟨hwx, hK'⟩
          refine ⟨?_, hK'⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          simp only [K, Finset.mem_insert, Finset.mem_singleton] at hK'
          have hza_adj : G.Adj z a := (SimpleGraph.mem_neighborFinset G z a).1 (hz_n.symm ▸ by simp)
          have hzb_adj : G.Adj z b := (SimpleGraph.mem_neighborFinset G z b).1 (hz_n.symm ▸ by simp)
          have hzc_adj : G.Adj z c := (SimpleGraph.mem_neighborFinset G z c).1 (hz_n.symm ▸ by simp)
          rcases hx with rfl | rfl | rfl <;> rcases hK' with rfl | rfl | rfl | rfl
          · exact hza_adj.symm
          · exact (hwx rfl).elim
          · exact he_ab
          · exact he_ac
          · exact hzb_adj.symm
          · exact he_ab.symm
          · exact (hwx rfl).elim
          · exact he_bc
          · exact hzc_adj.symm
          · exact he_ac.symm
          · exact he_bc.symm
          · exact (hwx rfl).elim
      have hpart : G.neighborFinset x = (G.neighborFinset x ∩ K) ∪ (G.neighborFinset x ∩ R) := by
        ext w; simp [R]; tauto
      have hdisj : Disjoint (G.neighborFinset x ∩ K) (G.neighborFinset x ∩ R) :=
        Finset.disjoint_left.2 fun w h1 h2 => (Finset.mem_sdiff.1 (Finset.mem_inter.1 h2).2).2 (Finset.mem_inter.1 h1).2
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj,
          hx_in, Finset.card_erase_of_mem (Finset.mem_insert_of_mem hx), hK_card]
      have heq_R : ((K.erase x ∪ G.neighborFinset x ∩ R) ∩ R) = G.neighborFinset x ∩ R := by
        ext w; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact ((Finset.mem_sdiff.1 h2).2 (Finset.mem_of_mem_erase h1)).elim
          · exact h1
        · intro h; exact ⟨Or.inr h, h.2⟩
      rw [heq_R]
    rw [Finset.sum_congr rfl hdeg_x, Finset.sum_add_distrib]
    have hc3 : ({a, b, c} : Finset V).card = 3 := by simp [hab, hac, hbc]
    simp [hc3]; ring
  have hk_ge3 : 3 ≤ ∑ x ∈ ({a, b, c} : Finset V), (G.neighborFinset x ∩ R).card := by
    by_contra hlt
    let T : Finset V := ({a, b, c} : Finset V).filter (fun x => (G.neighborFinset x ∩ R).Nonempty)
    have hT_le2 : T.card ≤ 2 := by
      calc T.card = ∑ _x ∈ T, 1 := by simp
        _ ≤ ∑ x ∈ T, (G.neighborFinset x ∩ R).card := Finset.sum_le_sum fun x hx =>
            Finset.card_pos.2 (Finset.mem_filter.1 hx).2
        _ ≤ ∑ x ∈ ({a, b, c} : Finset V), (G.neighborFinset x ∩ R).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
        _ ≤ 2 := by omega
    obtain ⟨p, q, hTsub, hpK, hqK, hpz, hqz⟩ : ∃ p q : V, T ⊆ {p, q} ∧ p ∈ K ∧ q ∈ K ∧ p ≠ z ∧ q ≠ z := by
      have hTcard : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
      have hmem_K : ∀ x ∈ T, x ∈ K ∧ x ≠ z := fun x hx => by
        have hx' := (Finset.mem_filter.1 hx).1
        refine ⟨Finset.mem_insert_of_mem hx', ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl | rfl <;> [exact hza.symm; exact hzb.symm; exact hzc.symm]
      rcases hTcard with h0 | h1 | h2
      · exact ⟨a, a, by rw [Finset.card_eq_zero.1 h0]; simp, by simp [K], by simp [K], hza.symm, hza.symm⟩
      · rcases Finset.card_eq_one.1 h1 with ⟨p, hp⟩
        obtain ⟨hpK, hpz⟩ := hmem_K p (hp.symm ▸ by simp)
        exact ⟨p, p, by simp [hp], hpK, hpK, hpz, hpz⟩
      · rcases Finset.card_eq_two.1 h2 with ⟨p, q, _, hpq⟩
        obtain ⟨hpK, hpz⟩ := hmem_K p (hpq.symm ▸ by simp)
        obtain ⟨hqK, hqz⟩ := hmem_K q (hpq.symm ▸ by simp)
        exact ⟨p, q, by simp [hpq], hpK, hqK, hpz, hqz⟩
    rcases hR_ne with ⟨r, hr⟩
    have hr_pq : r ∉ ({p, q} : Finset V) := fun hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      exact (Finset.mem_sdiff.1 hr).2 (hm.elim (fun h => h ▸ hpK) (fun h => h ▸ hqK))
    have hz_pq : z ∉ ({p, q} : Finset V) := by simp [hpz.symm, hqz.symm]
    have hpath := (h3.2 p q).2 z (by simpa using hz_pq) r (by simpa using hr_pq)
    rcases hpath with ⟨pw, _, hpwS⟩
    obtain ⟨t, ht, q', _, hq'sub, hq'first⟩ := first_hit_in_set pw (Kᶜ : Set V) (Finset.mem_sdiff.1 hr).2
    cases hrev : q'.reverse with
    | nil => exact (ht (by simp [K])).elim
    | @cons _ s _ hts _ =>
      have hs_q' : s ∈ q'.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
      have hsK : s ∈ K := by
        by_contra hns; exact G.ne_of_adj hts (hq'first s hs_q' hns).symm
      have htR : t ∈ R := Finset.mem_sdiff.2 ⟨Finset.mem_univ t, ht⟩
      have hs_ne_z : s ≠ z := fun h => by
        have ht_n : t ∈ G.neighborFinset z := (SimpleGraph.mem_neighborFinset G z t).2 (h ▸ hts.symm)
        rw [hz_n] at ht_n
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_n
        exact ht (by simp [K]; tauto)
      have hs_abc : s ∈ ({a, b, c} : Finset V) := by
        simp [K] at hsK; simpa using hsK.resolve_left hs_ne_z
      have hs_T : s ∈ T := Finset.mem_filter.2 ⟨hs_abc, ⟨t, Finset.mem_inter.2 ⟨(SimpleGraph.mem_neighborFinset G s t).2 hts.symm, htR⟩⟩⟩
      have hs_pq : s ∈ ({p, q} : Finset V) := hTsub hs_T
      exact hpwS s (hq'sub s hs_q') (by simpa using hs_pq)
  have hsum_all : ∑ v ∈ K, G.degree v + ∑ v ∈ R, G.degree v = 4 * Fintype.card V - 4 := by
    have hun : K ∪ R = Finset.univ := by ext v; simp [R]
    have hdisj : Disjoint K R := Finset.disjoint_left.2 fun v h1 h2 => (Finset.mem_sdiff.1 h2).2 h1
    rw [← Finset.sum_union hdisj, hun, G.sum_degrees_eq_twice_card_edges, he]; omega
  have hsum_R : ∑ v ∈ R, G.degree v ≤ 4 * R.card - 3 := by omega
  have hex_y : ∃ y ∈ R, G.degree y = 3 := by
    by_contra hall; push Not at hall
    have h4 : 4 * R.card ≤ ∑ v ∈ R, G.degree v := by
      calc 4 * R.card = ∑ _v ∈ R, 4 := by simp [mul_comm]
        _ ≤ ∑ v ∈ R, G.degree v := Finset.sum_le_sum fun v hv => by
            have := hdeg_ge v; have := hall v hv; omega
    omega
  have h7 : 7 ≤ Fintype.card V := by
    -- If `n = 5`, `|R| = 1`, `sum_R ≤ 1 < 3`, impossible!
    -- If `n = 6`, `|R| = 2`, `sum_R ≤ 5 < 6`, impossible!
    have : 3 * R.card ≤ ∑ v ∈ R, G.degree v := by
      calc 3 * R.card = ∑ _v ∈ R, 3 := by simp [mul_comm]
        _ ≤ ∑ v ∈ R, G.degree v := Finset.sum_le_sum fun v _ => hdeg_ge v
    omega
  exact ⟨h7, hex_y⟩

/-! ### Base Case `n = 5` -/

/-- Every 3-connected graph on 5 vertices with 8 edges has all 5 vertices good. -/
lemma card_goodSet_eq_five_of_card_eq_five [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h3 : IsThreeConnected G) (hcard : Fintype.card V = 5)
    (_he : G.edgeFinset.card = 8) :
    (goodSet G).card = 5 := by
  have hdeg_ge : ∀ v : V, 3 ≤ G.degree v := three_le_degree_of_isThreeConnected h3
  have hmiss : ∀ v : V, (Finset.univ.erase v \ G.neighborFinset v).card ≤ 1 := fun v => by
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun x hx =>
      Finset.mem_erase.2 ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v x).1 hx)).symm, Finset.mem_univ x⟩
    have := Finset.card_sdiff_add_card_eq_card hsub
    have h1 : (Finset.univ.erase v).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    have h2 : 3 ≤ (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_ge v
    omega
  have hcov : ∀ {x y z : V}, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z :=
    fun {x y z} hxy hxz hyz => by
      by_contra hno; push Not at hno
      have hsub : ({y, z} : Finset V) ⊆ Finset.univ.erase x \ G.neighborFinset x := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ _⟩,
            by simpa [SimpleGraph.mem_neighborFinset] using hno.1⟩
        · exact Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hxz.symm, Finset.mem_univ _⟩,
            by simpa [SimpleGraph.mem_neighborFinset] using hno.2⟩
      have h2 : 2 ≤ (Finset.univ.erase x \ G.neighborFinset x).card := by
        calc 2 = ({y, z} : Finset V).card := by simp [hyz]
          _ ≤ _ := Finset.card_le_card hsub
      have := hmiss x; omega
  have hall : goodSet G = Finset.univ := by
    ext v
    simp only [mem_goodSet, Finset.mem_univ, iff_true]
    have hnv : 3 ≤ (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg_ge v
    have hrem : (Finset.univ.erase v).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    rcases Finset.card_eq_four.1 hrem with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hEq⟩
    have hmem : ∀ x, x ∈ ({a, b, c, d} : Finset V) → x ≠ v := fun x hx =>
      (Finset.mem_erase.1 (hEq.symm ▸ hx)).1
    have h4cycle : ∃ (x₁ x₂ x₃ x₄ : V),
        ({x₁, x₂, x₃, x₄} : Finset V) = {a, b, c, d} ∧
        G.Adj x₁ x₂ ∧ G.Adj x₂ x₃ ∧ G.Adj x₃ x₄ ∧ G.Adj x₄ x₁ ∧
        x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧ x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄ := by
      by_cases hab' : G.Adj a b
      · by_cases hbc' : G.Adj b c
        · by_cases hcd' : G.Adj c d
          · by_cases hda' : G.Adj d a
            · exact ⟨a, b, c, d, rfl, hab', hbc', hcd', hda', hab, hac, had, hbc, hbd, hcd⟩
            · have hdb' : G.Adj d b := (hcov had.symm hbd.symm hab).resolve_left hda'
              have hac' : G.Adj a c := (hcov had hac hcd.symm).resolve_left (fun h => hda' h.symm)
              exact ⟨a, b, d, c, by ext x; simp; tauto, hab', hdb'.symm, hcd'.symm, hac'.symm,
                hab, had, hac, hbd, hbc, hcd.symm⟩
          · have hda' : G.Adj d a := (hcov hcd.symm had.symm hac.symm).resolve_left (fun h => hcd' h.symm)
            have hdb' : G.Adj d b := (hcov hcd.symm hbd.symm hbc.symm).resolve_left (fun h => hcd' h.symm)
            have hca' : G.Adj c a := (hcov hcd hac.symm had.symm).resolve_left hcd'
            exact ⟨a, c, b, d, by ext x; simp; tauto, hca'.symm, hbc'.symm, hdb'.symm, hda',
              hac, hab, had, hbc.symm, hcd, hbd⟩
        · have hbd' : G.Adj b d := (hcov hbc hbd hcd).resolve_left hbc'
          have hca' : G.Adj c a := (hcov hbc.symm hac.symm hab.symm).resolve_left (fun h => hbc' h.symm)
          have hcd' : G.Adj c d := (hcov hbc.symm hcd hbd).resolve_left (fun h => hbc' h.symm)
          exact ⟨a, b, d, c, by ext x; simp; tauto, hab', hbd', hcd'.symm, hca',
            hab, had, hac, hbd, hbc, hcd.symm⟩
      · have hac' : G.Adj a c := (hcov hab hac hbc).resolve_left hab'
        have had' : G.Adj a d := (hcov hab had hbd).resolve_left hab'
        have hbc' : G.Adj b c := (hcov hab.symm hbc hac).resolve_left (fun h => hab' h.symm)
        have hbd' : G.Adj b d := (hcov hab.symm hbd had).resolve_left (fun h => hab' h.symm)
        exact ⟨a, c, b, d, by ext x; simp; tauto, hac', hbc'.symm, hbd', had'.symm,
          hac, hab, had, hbc.symm, hcd, hbd⟩
    obtain ⟨x₁, x₂, x₃, x₄, hset, h12, h23, h34, h41, hn12, hn13, hn14, hn23, hn24, hn34⟩ := h4cycle
    let cy : G.Walk x₁ x₁ := .cons h12 (.cons h23 (.cons h34 (.cons h41 .nil)))
    have hcy : cy.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, by simp [cy], by simp [cy, hn12, hn13, hn14, hn23, hn24, hn34, Ne.symm]⟩
      simp [cy, hn12, hn13, hn14, hn23, hn24, hn34, hn12.symm, hn13.symm, hn14.symm]
    have hsub_n : G.neighborFinset v ⊆ {x₁, x₂, x₃, x₄} := fun x hx => by
      rw [hset, ← hEq]
      exact Finset.mem_erase.2 ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v x).1 hx)).symm, Finset.mem_univ x⟩
    obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hnv
    refine ⟨x₁, cy, hcy, ?_, s, hs_card, fun w hw => ?_⟩
    · simp only [cy, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h)
      · exact hmem x₁ (hset ▸ by simp) h.symm
      · exact hmem x₂ (hset ▸ by simp) h.symm
      · exact hmem x₃ (hset ▸ by simp) h.symm
      · exact hmem x₄ (hset ▸ by simp) h.symm
      · exact hmem x₁ (hset ▸ by simp) h.symm
    · have hw_n : w ∈ G.neighborFinset v := hs_sub hw
      have hw_4 : w ∈ ({x₁, x₂, x₃, x₄} : Finset V) := hsub_n hw_n
      refine ⟨?_, (SimpleGraph.mem_neighborFinset G v w).1 hw_n⟩
      simp only [cy, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_4
      tauto
  rw [hall, Finset.card_univ, hcard]

/-! ### Cut-Vertex Edge Bound & 2-Connectivity Criterion -/

/-- Any graph on `n ≥ 4` vertices with `e ≥ 2n - 3` that is not 2-connected contains a proper
induced subgraph on `X` (`4 ≤ |X| < n`) with `e(X) ≥ 2|X| - 2`. -/
lemma dense_piece_of_not_isTwoConnected [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : 4 ≤ Fintype.card V)
    (he : 2 * Fintype.card V - 3 ≤ G.edgeFinset.card)
    (hnot : ¬ IsTwoConnected G) :
    ∃ X : Finset V, 4 ≤ X.card ∧ X.card < Fintype.card V ∧
      2 * X.card - 2 ≤ (edgesIn G X).card := by
  have hnot_u : ¬ IsTwoConnectedSet G Finset.univ := fun h =>
    hnot ((isTwoConnected_iff_isTwoConnectedSet_univ G).2 h)
  have hsplit : ∃ (S A B : Finset V), S.card ≤ 1 ∧
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ Disjoint A S ∧ Disjoint B S ∧
      A ∪ B ∪ S = Finset.univ ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    by_cases hconn : IsConnectedSet G ((Finset.univ : Finset V) : Set V)
    · have ⟨x, hx⟩ : ∃ x : V, ¬ IsConnectedSet G ((Finset.univ.erase x : Finset V) : Set V) := by
        by_contra hall; push Not at hall
        exact hnot_u ⟨by simpa using (show 3 ≤ Fintype.card V by omega), fun x _ => hall x⟩
      have hne : (Finset.univ.erase x).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]; omega)
      obtain ⟨A, B, hA, hB, hAB, hun, hno⟩ := partition_of_not_isConnectedSet G (Finset.univ.erase x) hne hx
      refine ⟨{x}, A, B, by simp, hA, hB, hAB, ?_, ?_, ?_, hno⟩
      · simp only [Finset.disjoint_singleton_right]
        exact fun hm => (Finset.mem_erase.1 (hun ▸ Finset.mem_union_left B hm)).1 rfl
      · simp only [Finset.disjoint_singleton_right]
        exact fun hm => (Finset.mem_erase.1 (hun ▸ Finset.mem_union_right A hm)).1 rfl
      · rw [hun]; ext y; simp
    · obtain ⟨A, B, hA, hB, hAB, hun, hno⟩ :=
        partition_of_not_isConnectedSet G Finset.univ (Finset.card_pos.1 (by rw [Finset.card_univ]; omega)) hconn
      exact ⟨∅, A, B, by simp, hA, hB, hAB, by simp, by simp, by simpa using hun, hno⟩
  obtain ⟨S, A, B, hSc, hAne, hBne, hAB, hAS, hBS, hun, hno⟩ := hsplit
  let X := A ∪ S
  let Y := B ∪ S
  have hXY_un : X ∪ Y = Finset.univ := by
    ext v; simp only [X, Y, Finset.mem_union, Finset.mem_univ, iff_true]
    have hv : v ∈ A ∪ B ∪ S := hun ▸ Finset.mem_univ v
    simp only [Finset.mem_union] at hv; tauto
  have hXY_int : X ∩ Y = S := by
    ext v; simp only [X, Y, Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact (Finset.disjoint_left.1 hAB h1 h2).elim
      · exact h2
      · exact h1
      · exact h1
    · intro h; exact ⟨Or.inr h, Or.inr h⟩
  have hcov : ∀ x y, G.Adj x y → (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) := fun x y hxy => by
    have hx : x ∈ A ∪ B ∪ S := hun ▸ Finset.mem_univ x
    have hy : y ∈ A ∪ B ∪ S := hun ▸ Finset.mem_univ y
    simp only [Finset.mem_union] at hx hy
    rcases hx with (hx | hx) | hx <;> rcases hy with (hy | hy) | hy
    · exact Or.inl ⟨Finset.mem_union_left S hx, Finset.mem_union_left S hy⟩
    · exact (hno x hx y hy hxy).elim
    · exact Or.inl ⟨Finset.mem_union_left S hx, Finset.mem_union_right A hy⟩
    · exact (hno y hy x hx hxy.symm).elim
    · exact Or.inr ⟨Finset.mem_union_left S hx, Finset.mem_union_left S hy⟩
    · exact Or.inr ⟨Finset.mem_union_left S hx, Finset.mem_union_right B hy⟩
    · exact Or.inl ⟨Finset.mem_union_right A hx, Finset.mem_union_left S hy⟩
    · exact Or.inr ⟨Finset.mem_union_right B hx, Finset.mem_union_left S hy⟩
    · exact Or.inl ⟨Finset.mem_union_right A hx, Finset.mem_union_right A hy⟩
  have he_sum := card_edgesIn_union_eq G X Y hcov
  rw [hXY_un, edgesIn_univ, hXY_int] at he_sum
  have heS : (edgesIn G S).card = 0 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hSc with h0 | h1
    · rw [Finset.card_eq_zero.1 h0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he'; rw [mem_edgesIn] at he'
      induction e using Sym2.ind with | _ x _ => exact Finset.notMem_empty x (he'.2 x (by simp))
    · rcases Finset.card_eq_one.1 h1 with ⟨x, hx⟩; rw [hx, card_edgesIn_singleton]
  have hcard_sum : X.card + Y.card = Fintype.card V + S.card := by
    have := Finset.card_union_add_card_inter X Y
    rw [hXY_un, Finset.card_univ, hXY_int] at this; exact this.symm
  have hX_lt : X.card < Fintype.card V := by
    have h1 : 1 ≤ B.card := Finset.card_pos.2 hBne
    have h2 : Y.card = B.card + S.card := Finset.card_union_of_disjoint hBS
    omega
  have hY_lt : Y.card < Fintype.card V := by
    have h1 : 1 ≤ A.card := Finset.card_pos.2 hAne
    have h2 : X.card = A.card + S.card := Finset.card_union_of_disjoint hAS
    omega
  have hX_pos : 1 ≤ X.card := by
    have h1 : 1 ≤ A.card := Finset.card_pos.2 hAne
    have h2 : X.card = A.card + S.card := Finset.card_union_of_disjoint hAS
    omega
  have hY_pos : 1 ≤ Y.card := by
    have h1 : 1 ≤ B.card := Finset.card_pos.2 hBne
    have h2 : Y.card = B.card + S.card := Finset.card_union_of_disjoint hBS
    omega
  have hsmall_bound : ∀ Z : Finset V, 1 ≤ Z.card → Z.card ≤ 3 →
      (edgesIn G Z).card ≤ Z.card * (Z.card - 1) / 2 := fun Z _ _ => by
    have hi := twice_card_edgeFinset_le (G.induce (Z : Set V))
    have hcZ : Fintype.card (Z : Set V) = Z.card := Fintype.card_coe Z
    rw [card_edgeFinset_induce_eq_card_edgesIn, hcZ] at hi; omega
  have hS_lt_X : X.card = 1 → S.card = 0 := fun h1 => by
    have := Finset.card_pos.2 hAne; have := Finset.card_union_of_disjoint hAS; omega
  have hS_lt_Y : Y.card = 1 → S.card = 0 := fun h1 => by
    have := Finset.card_pos.2 hBne; have := Finset.card_union_of_disjoint hBS; omega
  have hgt_one : ∀ Z : Finset V, 2 ≤ Z.card → 2 * Z.card - 2 ≤ (edgesIn G Z).card → 4 ≤ Z.card :=
    fun Z h2 hZe => by
      by_contra hlt; have hb := hsmall_bound Z (by omega) (by omega)
      have hZc : Z.card = 2 ∨ Z.card = 3 := by omega
      rcases hZc with hc | hc <;> rw [hc] at hb hZe <;> omega
  by_cases hX1 : X.card = 1
  · have hS0 : S.card = 0 := hS_lt_X hX1
    have heX0 : (edgesIn G X).card = 0 := by have hb := hsmall_bound X hX_pos (by omega); rw [hX1] at hb; omega
    have hYe : 2 * Y.card - 2 ≤ (edgesIn G Y).card := by omega
    exact ⟨Y, hgt_one Y (by omega) hYe, hY_lt, hYe⟩
  by_cases hY1 : Y.card = 1
  · have hS0 : S.card = 0 := hS_lt_Y hY1
    have heY0 : (edgesIn G Y).card = 0 := by have hb := hsmall_bound Y hY_pos (by omega); rw [hY1] at hb; omega
    have hXe : 2 * X.card - 2 ≤ (edgesIn G X).card := by omega
    exact ⟨X, hgt_one X (by omega) hXe, hX_lt, hXe⟩
  by_cases hXe : 2 * X.card - 2 ≤ (edgesIn G X).card
  · exact ⟨X, hgt_one X (by omega) hXe, hX_lt, hXe⟩
  · have hYe : 2 * Y.card - 2 ≤ (edgesIn G Y).card := by omega
    exact ⟨Y, hgt_one Y (by omega) hYe, hY_lt, hYe⟩

/-! ### Edge-Pair & Apex Lifting Lemmas -/

/-- Replace two edges `s(a, b)` and `s(b, c)` sharing endpoint `b` in `G'` by two internally
disjoint simple paths `r₁ : f a → f b` and `r₂ : f b → f c` in `G` whose internal vertices avoid
`f '' V` and each other. Lifts any good vertex `v ∉ {a, b, c}` of `G'` to `f v` in `G`. -/
lemma isGoodVertex_replace_two_edges_share {G' : SimpleGraph V} {G : SimpleGraph W}
    (f : V ↪ W) {a b c v : V}
    (hsub : ∀ x y : V, G'.Adj x y → s(x, y) ≠ s(a, b) → s(x, y) ≠ s(b, c) → G.Adj (f x) (f y))
    (hab : a ≠ b) (hbc : b ≠ c)
    (hv : IsGoodVertex G' v)
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (r₁ : G.Walk (f a) (f b)) (hr₁ : r₁.IsPath)
    (hr₁_int : ∀ x ∈ r₁.support, ∀ y : V, x = f y → y = a ∨ y = b)
    (r₂ : G.Walk (f b) (f c)) (hr₂ : r₂.IsPath)
    (hr₂_int : ∀ x ∈ r₂.support, ∀ y : V, x = f y → y = b ∨ y = c)
    (hr12 : ∀ x ∈ r₁.support, x ∈ r₂.support → x = f b) :
    IsGoodVertex G (f v) := by
  classical
  let G₁ : SimpleGraph W := addEdge G (f b) (f c)
  let S : Set W := Set.range f ∪ {x | x ∈ r₁.support}
  have hfS : ∀ x : V, f x ∈ S := fun x => Or.inl ⟨x, rfl⟩
  let fS : V ↪ S := ⟨fun x => ⟨f x, hfS x⟩, fun _ _ h => f.injective (congrArg Subtype.val h)⟩
  have hv₁_S : IsGoodVertex (G₁.induce S) ⟨f v, hfS v⟩ := by
    let r₁m : G₁.Walk (f a) (f b) := r₁.map (Hom.ofLE (le_addEdge G (f b) (f c)))
    have hr₁m_sub : ∀ x ∈ r₁m.support, x ∈ S := fun x hx =>
      Or.inr (by simpa [r₁m, Walk.support_map] using hx)
    have hmap_val : ∀ {x y : W} (w : G₁.Walk x y) (hw : ∀ z ∈ w.support, z ∈ S),
        (w.induce S hw).support.map Subtype.val = w.support := by
      intro x y w hw; induction w with
      | nil => rfl
      | cons _ _ ih => simp only [Walk.induce_cons, Walk.support_cons, List.map_cons, ih]
    refine isGoodVertex_replace_edge fS ?_ hab hv hva hvb (r₁m.induce S hr₁m_sub) ?_ ?_
    · intro x y hxy hne1
      by_cases hne2 : s(x, y) = s(b, c)
      · rw [Sym2.eq_iff] at hne2
        refine addEdge_adj.2 (Or.inr ⟨?_, f.injective.ne (G'.ne_of_adj hxy)⟩)
        rcases hne2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
      · exact le_addEdge G (f b) (f c) (hsub x y hxy hne1 hne2)
    · rw [Walk.isPath_def]
      have hmap : (r₁m.induce S hr₁m_sub).support.map Subtype.val = r₁.support := by
        rw [hmap_val]; simp [r₁m, Walk.support_map]
      exact List.Nodup.of_map Subtype.val (hmap.symm ▸ hr₁.support_nodup)
    · intro x hx y hy
      have hx' : x.val ∈ r₁.support := by
        have hm : x.val ∈ r₁m.support := by
          rw [← hmap_val r₁m hr₁m_sub]; exact List.mem_map_of_mem hx
        simpa [r₁m, Walk.support_map] using hm
      exact hr₁_int x.val hx' y (congrArg Subtype.val hy)
  let embS : S ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
  refine isGoodVertex_replace_edge (G' := G₁.induce S) (G := G)
    embS (a := (⟨f b, hfS b⟩ : S)) (b := (⟨f c, hfS c⟩ : S))
    (v := (⟨f v, hfS v⟩ : S)) ?_
    (show (⟨f b, hfS b⟩ : S) ≠ ⟨f c, hfS c⟩ from fun h => hbc (f.injective (congrArg Subtype.val h)))
    hv₁_S
    (fun h => hvb (f.injective (congrArg Subtype.val h)))
    (fun h => hvc (f.injective (congrArg Subtype.val h)))
    (r₂.copy rfl rfl) (by simpa using hr₂) ?_
  · intro x y hxy hne
    rcases addEdge_adj.1 hxy with h | ⟨hpair, _⟩
    · exact h
    · exfalso; apply hne
      rw [Sym2.eq_iff]
      rcases hpair with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩
      · exact Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩
  · intro x hx y hxy
    subst hxy
    rcases y.property with ⟨z, hz⟩ | hxr1
    · rcases hr₂_int (f z) (hz ▸ hx) z rfl with rfl | rfl
      · exact Or.inl (Subtype.ext hz.symm)
      · exact Or.inr (Subtype.ext hz.symm)
    · exact Or.inl (Subtype.ext (hr12 y.val hxr1 hx))

/-- Lift a good vertex `some a` from `addApex F a b c` to `Gbig` by replacing `b - none - c`
with a simple path `r : f b → f c` avoiding `f '' V` internally and passing through a neighbor
`t ∉ f '' V` of `f a`. -/
lemma isGoodVertex_of_add_apex_hit {F : SimpleGraph V} {Gbig : SimpleGraph W}
    (f : V ↪ W) (hsub : ∀ x y : V, F.Adj x y → Gbig.Adj (f x) (f y))
    {a b c : V}
    (hv : IsGoodVertex (addApex F a b c) (some a))
    (r : Gbig.Walk (f b) (f c)) (hr : r.IsPath)
    (hr_int : ∀ x ∈ r.support, ∀ y : V, x = f y → y = b ∨ y = c)
    {t : W} (htr : t ∈ r.support) (ht_out : ∀ y : V, t ≠ f y) (ht_adj : Gbig.Adj (f a) t) :
    IsGoodVertex Gbig (f a) := by
  classical
  rcases hv with ⟨u, cy, hcy, hna, s, hs, hsw⟩
  by_cases hnone : none ∈ cy.support
  · obtain ⟨ox, oy, p, hoxy, hnx, hny, hp_path, hnn, hp_len, hsup, _⟩ :=
      cycle_split_at_vertex hcy hnone
    cases ox with
    | none => exact ((addApex F a b c).loopless.irrefl none hnx).elim
    | some x =>
      cases oy with
      | none => exact ((addApex F a b c).loopless.irrefl none hny).elim
      | some y =>
        have hxy : x ≠ y := fun heq => hoxy (by simp [heq])
        have hxa : x ≠ a := fun heq => hna (heq ▸ (hsup (some x)).2 (Or.inr (Walk.start_mem_support p)))
        have hya : y ≠ a := fun heq => hna (heq ▸ (hsup (some y)).2 (Or.inr (Walk.end_mem_support p)))
        have hxy_bc : (x = b ∧ y = c) ∨ (x = c ∧ y = b) := by
          rcases hnx with rfl | rfl | rfl
          · exact (hxa rfl).elim
          · rcases hny with rfl | rfl | rfl
            · exact (hya rfl).elim
            · exact (hxy rfl).elim
            · exact Or.inl ⟨rfl, rfl⟩
          · rcases hny with rfl | rfl | rfl
            · exact (hya rfl).elim
            · exact Or.inr ⟨rfl, rfl⟩
            · exact (hxy rfl).elim
        obtain ⟨q0, hqs0, _, hql0, hqp0, _⟩ :=
          exists_dropNoneWalk (fun _ _ h => h) p hnn
        have hq0_path : q0.IsPath := hqp0 hp_path
        let hom : F →g Gbig := ⟨f, fun h => hsub _ _ h⟩
        let q : Gbig.Walk (f x) (f y) := q0.map hom
        have hq_path : q.IsPath := (Walk.isPath_map_iff_of_injective f.injective).2 hq0_path
        have hq_len : q.length = p.length := by simp [q, hql0]
        obtain ⟨r', hr'_path, hr'_int, ht_r'⟩ :
            ∃ r' : Gbig.Walk (f y) (f x), r'.IsPath ∧
              (∀ z ∈ r'.support, ∀ w : V, z = f w → w = y ∨ w = x) ∧ t ∈ r'.support := by
          rcases hxy_bc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨r.reverse, hr.reverse,
              fun z hz w hw => (hr_int z (by simpa [Walk.support_reverse] using hz) w hw).symm,
              by simpa [Walk.support_reverse] using htr⟩
          · exact ⟨r, hr, hr_int, htr⟩
        have hr'_len : 2 ≤ r'.length := by
          have haux : ∀ {u₀ w₀ : W} (w : Gbig.Walk u₀ w₀), t ∈ w.support → t ≠ u₀ → t ≠ w₀ → 2 ≤ w.length := by
            intro u₀ w₀ w ht h1 h2
            cases w with
            | nil => simp at ht; exact (h1 ht).elim
            | cons _ rest =>
              cases rest with
              | nil => simp at ht; exact (ht.elim h1 h2).elim
              | cons _ _ => simp
          exact haux r' ht_r' (ht_out y) (ht_out x)
        have hcy_new : (q.append r').IsCycle := by
          refine isCycle_append_of_inter hq_path hr'_path (f.injective.ne hxy) (by omega) ?_
          intro z hzq hzr
          have hzq' : z ∈ q0.support.map hom := by simpa [q, Walk.support_map] using hzq
          rw [List.mem_map] at hzq'
          rcases hzq' with ⟨w, _, rfl⟩
          rcases hr'_int (hom w) hzr w rfl with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        let gmap : Option V → W := fun o => match o with | none => t | some w => f w
        have hmap_inj : Function.Injective gmap := by
          intro o₁ o₂ h
          cases o₁ with
          | none => cases o₂ with
            | none => rfl
            | some w => exact (ht_out w h).elim
          | some w₁ => cases o₂ with
            | none => exact (ht_out w₁ h.symm).elim
            | some w₂ => exact congrArg some (f.injective h)
        refine ⟨f x, q.append r', hcy_new, ?_, s.image gmap, ?_, ?_⟩
        · rw [mem_support_append_iff]
          rintro (hva | hvr)
          · have hva' : hom a ∈ q0.support.map hom := by
              change f a ∈ q.support at hva
              rw [show q.support = q0.support.map hom from Walk.support_map _ _] at hva; exact hva
            rw [List.mem_map] at hva'
            rcases hva' with ⟨w, hw, hfw⟩
            have hwa : w = a := f.injective hfw
            exact hna ((hsup (some a)).2 (Or.inr (by rw [← hqs0]; exact List.mem_map_of_mem (hwa ▸ hw))))
          · rcases hr'_int (f a) hvr a rfl with h1 | h2
            · exact hya h1.symm
            · exact hxa h2.symm
        · rw [Finset.card_image_of_injective _ hmap_inj, hs]
        · intro w hw
          rcases Finset.mem_image.1 hw with ⟨o, ho, rfl⟩
          obtain ⟨hm, hadj⟩ := hsw o ho
          cases o with
          | none =>
            exact ⟨(mem_support_append_iff q r' t).2 (Or.inr ht_r'), ht_adj⟩
          | some w' =>
            have hmp : some w' ∈ p.support := by
              rcases (hsup (some w')).1 hm with h0 | h1
              · simp at h0
              · exact h1
            have hmq0 : w' ∈ q0.support := by
              rw [← hqs0, List.mem_map] at hmp
              rcases hmp with ⟨z, hz, hz_eq⟩
              exact (Option.some.inj hz_eq) ▸ hz
            exact ⟨(mem_support_append_iff q r' (f w')).2
                (Or.inl (by change hom w' ∈ q.support; rw [show q.support = q0.support.map hom from Walk.support_map _ _]; exact List.mem_map_of_mem hmq0)),
              hsub a w' hadj⟩
  · cases u with
    | none => exact (hnone (Walk.start_mem_support cy)).elim
    | some u₀ =>
      have hns : none ∉ s := fun hm => hnone (hsw none hm).1
      let s' : Finset V := s.filterMap id (by
        intro o₁ o₂ x hx₁ hx₂; cases o₁ <;> cases o₂ <;> simp_all)
      have hs'_map : s'.image some = s := by
        ext x; cases x with
        | none => simp [s', hns]
        | some y => simp [s']
      have hs'_card : s'.card = 3 := by
        rw [← Finset.card_image_of_injective s' (Option.some_injective V), hs'_map, hs]
      obtain ⟨cy0, hqs0, _, _, _, hcy0_fn⟩ :=
        exists_dropNoneWalk (fun _ _ h => h) cy hnone
      have hgv : IsGoodVertex F a := by
        refine ⟨u₀, cy0, hcy0_fn rfl hcy, ?_, s', hs'_card, ?_⟩
        · intro hma; exact hna (by rw [← hqs0]; exact List.mem_map_of_mem hma)
        · intro w hw
          have hmem : some w ∈ s := by rw [← hs'_map]; exact Finset.mem_image_of_mem some hw
          obtain ⟨hm, ha⟩ := hsw (some w) hmem
          rw [← hqs0, List.mem_map] at hm
          rcases hm with ⟨z, hz, hz_eq⟩
          exact ⟨(Option.some.inj hz_eq) ▸ hz, ha⟩
      exact isGoodVertex_of_embedding ⟨f, fun h => hsub _ _ h⟩ f.injective hgv

/-! ### Menger Path Lemmas Inside Watkins–Mesner Branches -/

/-- In a 3-connected graph `G`, if `K` is a branch with boundary `{u, w}` and unique edge `a - z`
to the outside of `K ∪ {u, w}`, and `p : u → w` is a simple path passing through `a` inside
`K ∪ {u, w}`, then:
1. `w` has a neighbor `s ∈ K`, and there is a simple path `u → a` in `K ∪ {u}` through `s`.
2. `u` has a neighbor `t ∈ K`, and there is a simple path `w → a` in `K ∪ {w}` through `t`. -/
lemma path_in_branch_hitting_neighbor [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h3 : IsThreeConnected G) {K : Finset V} {u w a z : V}
    (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z)
    (huK : u ∉ K) (hwK : w ∉ K) (hzK : z ∉ K) (haK : a ∈ K)
    (hbound : ∀ y ∈ K, ∀ t : V, G.Adj y t → t ∈ K ∨ t = u ∨ t = w ∨ (y = a ∧ t = z))
    {p : G.Walk u w} (hp : p.IsPath) (ha_p : a ∈ p.support)
    (hp_in : ∀ y ∈ p.support, y = u ∨ y = w ∨ y ∈ K) :
    (∃ s ∈ K, G.Adj w s ∧ ∃ q : G.Walk u a, q.IsPath ∧ s ∈ q.support ∧
      ∀ y ∈ q.support, y = u ∨ y ∈ K) ∧
    (∃ t ∈ K, G.Adj u t ∧ ∃ q : G.Walk w a, q.IsPath ∧ t ∈ q.support ∧
      ∀ y ∈ q.support, y = w ∨ y ∈ K) := by
  have one_dir : ∀ {u' w' : V}, u' ≠ w' → u' ≠ z → w' ≠ z → u' ∉ K → w' ∉ K →
      (∀ y ∈ K, ∀ t : V, G.Adj y t → t ∈ K ∨ t = u' ∨ t = w' ∨ (y = a ∧ t = z)) →
      ∀ {p' : G.Walk u' w'}, p'.IsPath → a ∈ p'.support →
      (∀ y ∈ p'.support, y = u' ∨ y = w' ∨ y ∈ K) →
      ∃ s ∈ K, G.Adj w' s ∧ ∃ q : G.Walk u' a, q.IsPath ∧ s ∈ q.support ∧
        ∀ y ∈ q.support, y = u' ∨ y ∈ K := by
    intro u' w' huw' huz' hwz' huK' hwK' hbd' p' hp' ha_p' hp_in'
    obtain ⟨s, hsK, hws⟩ : ∃ s ∈ K, G.Adj w' s := by
      have hpath := (h3.2 u' z).2 a (by simp [show a ≠ u' from fun h => huK' (h ▸ haK),
        show a ≠ z from fun h => hzK (h ▸ haK)]) w' (by simp [huw'.symm, hwz'])
      rcases hpath with ⟨pw, _, hpwS⟩
      obtain ⟨t, ht, q, _, hqsub, hqfirst⟩ := first_hit_in_set pw (Kᶜ : Set V) hwK'
      cases hr : q.reverse with
      | nil => exact (ht haK).elim
      | @cons _ s' _ hts' _ =>
        have hs'_q : s' ∈ q.support := by
          rw [← List.mem_reverse, ← Walk.support_reverse, hr]; simp
        have hs'K : s' ∈ K := by
          by_contra hns; exact G.ne_of_adj hts' (hqfirst s' hs'_q hns).symm
        have ht_nu : t ≠ u' := fun h => hpwS t (hqsub t (Walk.end_mem_support q)) (by simp [h])
        have ht_nz : t ≠ z := fun h => hpwS t (hqsub t (Walk.end_mem_support q)) (by simp [h])
        rcases hbd' s' hs'K t hts'.symm with h | h | h | ⟨_, h⟩
        · exact (ht h).elim
        · exact (ht_nu h).elim
        · exact ⟨s', hs'K, h ▸ hts'⟩
        · exact (ht_nz h).elim
    refine ⟨s, hsK, hws, ?_⟩
    by_cases hsa : s = a
    · let q : G.Walk u' a := p'.takeUntil a ha_p'
      refine ⟨q, hp'.takeUntil ha_p', hsa ▸ Walk.end_mem_support q, fun y hy => ?_⟩
      have hyt := Walk.support_takeUntil_subset_support p' ha_p' hy
      rcases hp_in' y hyt with rfl | hyw | hK
      · exact Or.inl rfl
      · exfalso
        have hnd : (q.support ++ (p'.dropUntil a ha_p').support.tail).Nodup := by
          have hsp : p'.support = q.support ++ (p'.dropUntil a ha_p').support.tail := by
            have hts := congrArg Walk.support (Walk.take_spec p' ha_p')
            rw [Walk.support_append] at hts
            exact hts.symm
          rw [← hsp]; exact hp'.support_nodup
        have hwt : y ∈ (p'.dropUntil a ha_p').support.tail := by
          cases hc : p'.dropUntil a ha_p' with
          | nil => exact (hwK' (hyw ▸ haK)).elim
          | cons _ rest => simp only [Walk.support_cons, List.tail_cons]; exact hyw ▸ Walk.end_mem_support rest
        exact (List.nodup_append.1 hnd).2.2 y hy y hwt rfl
      · exact Or.inr hK
    · let S : Finset V := insert u' K
      let T : Finset V := {u', a}
      have hsS : s ∈ S := Finset.mem_insert_of_mem hsK
      have hTS : T ⊆ S := by
        intro x hx; simp [T] at hx; rcases hx with rfl | rfl
        · exact Finset.mem_insert_self _ K
        · exact Finset.mem_insert_of_mem haK
      have hsT : s ∉ T := by
        simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => huK' (h ▸ hsK), hsa⟩
      have hT2 : 2 ≤ T.card := by
        rw [Finset.card_pair (show u' ≠ a from fun h => huK' (h ▸ haK))]
      obtain ⟨t₁, ht₁, t₂, ht₂, ht12, q₁, q₂, hq₁, hq₂, hq₁S, hq₂S, _, _, h12⟩ :=
        menger_two_paths_to_set_local hsS hTS hsT hT2 (fun x _ hxs => by
          have hchoose : ∃ t ∈ T, t ≠ x := by
            by_cases hxu : x = u'
            · exact ⟨a, by simp [T], fun h => huK' ((h.trans hxu) ▸ haK)⟩
            · exact ⟨u', by simp [T], Ne.symm hxu⟩
          obtain ⟨t, htT, htx⟩ := hchoose
          have ht_nw : t ≠ w' := by
            simp [T] at htT; rcases htT with rfl | rfl
            · exact huw'
            · exact fun h => hwK' (h ▸ haK)
          have hpath := (h3.2 w' x).2 s (by simp [show s ≠ w' from fun h => hwK' (h ▸ hsK), hxs.symm])
            t (by simp [ht_nw, htx])
          rcases hpath with ⟨pw, _, hpwS⟩
          have ht_K_or : t ∉ K ∨ t = a := by
            simp [T] at htT; rcases htT with rfl | rfl
            · exact Or.inl huK'
            · exact Or.inr rfl
          by_cases hpw_out : ∃ y ∈ pw.support, y ∉ K
          · rcases hpw_out with ⟨y₀, hy₀, hny₀⟩
            let pw' := pw.takeUntil y₀ hy₀
            obtain ⟨y, hy, q, hqp, hqsub, hqfirst⟩ := first_hit_in_set pw' (Kᶜ : Set V) hny₀
            have hq_pw : ∀ r ∈ q.support, r ∈ pw.support := fun r hr =>
              Walk.support_takeUntil_subset_support pw hy₀ (hqsub r hr)
            cases hrev : q.reverse with
            | nil => exact (hy hsK).elim
            | @cons _ r _ hyr _ =>
              have hr_q : r ∈ q.support := by
                rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
              have hrK : r ∈ K := by
                by_contra hnr; exact G.ne_of_adj hyr (hqfirst r hr_q hnr).symm
              have hy_nw : y ≠ w' := fun h => hpwS y (hq_pw y (Walk.end_mem_support q)) (by simp [h])
              have hy_nx : y ≠ x := fun h => hpwS y (hq_pw y (Walk.end_mem_support q)) (by simp [h])
              rcases hbd' r hrK y hyr.symm with h | h | h | ⟨hra, _⟩
              · exact (hy h).elim
              · refine ⟨u', by simp [T], h ▸ hy_nx, q.copy rfl h, by simpa using hqp, fun v' hv' => ?_⟩
                have hv'q : v' ∈ q.support := by simpa using hv'
                have hv'S : v' ∈ S := by
                  by_cases hvy : v' = y
                  · subst hvy; exact h ▸ Finset.mem_insert_self u' K
                  · have hv'K : v' ∈ K := by by_contra hnv; exact hvy (hqfirst v' hv'q hnv)
                    exact Finset.mem_insert_of_mem hv'K
                exact Finset.mem_coe.2 (Finset.mem_erase.2
                  ⟨fun heq => hpwS v' (hq_pw v' hv'q) (by simp [heq]), hv'S⟩)
              · exact (hy_nw h).elim
              · have ha_q : a ∈ q.support := hra ▸ hr_q
                have ha_nx : a ≠ x := fun h => hpwS a (hq_pw a ha_q) (by simp [h])
                refine ⟨a, by simp [T], ha_nx, q.takeUntil a ha_q, hqp.takeUntil ha_q, fun v' hv' => ?_⟩
                have hv'q : v' ∈ q.support := Walk.support_takeUntil_subset_support q ha_q hv'
                have hvy : v' ≠ y := fun heq => by
                  have hnd : ((q.takeUntil a ha_q).support ++ (q.dropUntil a ha_q).support.tail).Nodup := by
                    have hts := congrArg Walk.support (Walk.take_spec q ha_q)
                    rw [Walk.support_append] at hts
                    exact hts.symm ▸ hqp.support_nodup
                  have hyt : y ∈ (q.dropUntil a ha_q).support.tail := by
                    cases hc : q.dropUntil a ha_q with
                    | nil => exact (hy haK).elim
                    | cons _ rest => simp only [Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support rest
                  exact (List.nodup_append.1 hnd).2.2 y (heq ▸ hv') y hyt rfl
                have hv'K : v' ∈ K := by by_contra hnv; exact hvy (hqfirst v' hv'q hnv)
                exact Finset.mem_coe.2 (Finset.mem_erase.2
                  ⟨fun heq => hpwS v' (hq_pw v' hv'q) (by simp [heq]), Finset.mem_insert_of_mem hv'K⟩)
          · push Not at hpw_out
            have htK : t ∈ K := hpw_out t (Walk.end_mem_support pw)
            have hta : t = a := ht_K_or.resolve_left (fun h => h htK)
            refine ⟨a, by simp [T], hta ▸ htx, (pw.copy rfl hta).toPath, ((pw.copy rfl hta).toPath).isPath, fun v' hv' => ?_⟩
            have hv'p : v' ∈ pw.support := by
              have := Walk.support_toPath_subset_support (pw.copy rfl hta) hv'
              simpa using this
            exact Finset.mem_coe.2 (Finset.mem_erase.2
              ⟨fun heq => hpwS v' hv'p (by simp [heq]), Finset.mem_insert_of_mem (hpw_out v' hv'p)⟩))
      simp [T] at ht₁ ht₂
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
      · exact (ht12 rfl).elim
      · refine ⟨q₁.reverse.append q₂,
          isPath_append_of_inter hq₁.reverse hq₂ (fun x hx1 hx2 =>
            h12 x (by simpa [Walk.support_reverse] using hx1) hx2),
          (mem_support_append_iff _ _ s).2 (Or.inr (Walk.start_mem_support q₂)), fun y hy => ?_⟩
        rcases (mem_support_append_iff _ _ y).1 hy with h1 | h2
        · simpa [S] using hq₁S y (by simpa [Walk.support_reverse] using h1)
        · simpa [S] using hq₂S y h2
      · refine ⟨q₂.reverse.append q₁,
          isPath_append_of_inter hq₂.reverse hq₁ (fun x hx2 hx1 =>
            h12 x hx1 (by simpa [Walk.support_reverse] using hx2)),
          (mem_support_append_iff _ _ s).2 (Or.inr (Walk.start_mem_support q₁)), fun y hy => ?_⟩
        rcases (mem_support_append_iff _ _ y).1 hy with h2 | h1
        · simpa [S] using hq₂S y (by simpa [Walk.support_reverse] using h2)
        · simpa [S] using hq₁S y h1
      · exact (ht12 rfl).elim
  exact ⟨one_dir huw huz hwz huK hwK hbound hp ha_p hp_in,
    one_dir huw.symm hwz huz hwK huK
      (fun y hy t hyt => by rcases hbound y hy t hyt with h | h | h | h <;> tauto)
      hp.reverse (by simpa [Walk.support_reverse] using ha_p)
      (fun y hy => by rcases hp_in y (by simpa [Walk.support_reverse] using hy) with h | h | h <;> tauto)⟩

/-- In a 3-connected graph `G`, if `D` is disjoint from `B₁`, `B₁ ∪ D` has no edges outside
`B₁ ∪ D ∪ {w}` except from `{u₁, u₂, u₃} ⊆ B₁`, and `d ∈ D` is adjacent to `w`, then there exist
two distinct `uᵢ, uⱼ ∈ {u₁, u₂, u₃}` and internally disjoint simple paths `d → uᵢ`, `d → uⱼ` inside
`B₁ ∪ D`. -/
lemma two_paths_from_D_to_B1 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h3 : IsThreeConnected G) {B₁ D : Finset V} {u₁ u₂ u₃ w d : V}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hu₁ : u₁ ∈ B₁) (hu₂ : u₂ ∈ B₁) (hu₃ : u₃ ∈ B₁)
    (hBD : Disjoint B₁ D) (hwS : w ∉ B₁ ∪ D) (hd : d ∈ D)
    (hbound : ∀ x ∈ B₁ ∪ D, ∀ y : V, G.Adj x y →
      y ∈ B₁ ∪ D ∨ y = w ∨ x = u₁ ∨ x = u₂ ∨ x = u₃) :
    ∃ t₁ ∈ ({u₁, u₂, u₃} : Finset V), ∃ t₂ ∈ ({u₁, u₂, u₃} : Finset V), t₁ ≠ t₂ ∧
      ∃ (p₁ : G.Walk d t₁) (p₂ : G.Walk d t₂),
        p₁.IsPath ∧ p₂.IsPath ∧
        (∀ x ∈ p₁.support, x ∈ B₁ ∪ D) ∧ (∀ x ∈ p₂.support, x ∈ B₁ ∪ D) ∧
        (∀ x ∈ p₁.support, x ∈ ({u₁, u₂, u₃} : Finset V) → x = t₁) ∧
        (∀ x ∈ p₂.support, x ∈ ({u₁, u₂, u₃} : Finset V) → x = t₂) ∧
        (∀ x ∈ p₁.support, x ∈ p₂.support → x = d) := by
  let S : Finset V := B₁ ∪ D
  let T : Finset V := {u₁, u₂, u₃}
  have hdS : d ∈ S := Finset.mem_union_right B₁ hd
  have hTS : T ⊆ S := fun x hx => by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_union_left D (by assumption)
  have hdT : d ∉ T := fun hm => by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl <;> exact Finset.disjoint_left.1 hBD (by assumption) hd
  have hT2 : 2 ≤ T.card := by simp [T, h12, h13, h23]
  exact menger_two_paths_to_set_local hdS hTS hdT hT2 (fun x _ hxd => by
    have hchoose : ∃ t ∈ T, t ≠ x := by
      by_cases h1 : u₁ = x
      · exact ⟨u₂, by simp [T], h1 ▸ h12.symm⟩
      · exact ⟨u₁, by simp [T], h1⟩
    obtain ⟨t, htT, htx⟩ := hchoose
    have hdw : d ≠ w := fun h => hwS (h ▸ hdS)
    have htw : t ≠ w := fun h => hwS (h ▸ hTS htT)
    obtain ⟨pw, _, hpwS⟩ := (h3.2 w x).2 d (by simp [hdw, hxd.symm]) t (by simp [htw, htx])
    obtain ⟨y, hy, q, hqp, hqsub, hqfirst⟩ := first_hit_in_set pw (T : Set V) htT
    have hy_in_S : y ∈ S := hTS hy
    have hy_nx : y ≠ x := fun h => hpwS y (hqsub y (Walk.end_mem_support q)) (by simp [h])
    refine ⟨y, hy, hy_nx, q, hqp, fun v' hv' => Finset.mem_coe.2 (Finset.mem_erase.2
      ⟨fun h => hpwS v' (hqsub v' hv') (by simp [h]), ?_⟩)⟩
    by_contra hv'_nS
    obtain ⟨y', hy', q', _, hq'sub, hq'first⟩ := first_hit_in_set (q.takeUntil v' hv') (Sᶜ : Set V) hv'_nS
    cases hrev : q'.reverse with
    | nil => exact (hy' hdS).elim
    | @cons _ r _ hyr _ =>
      have hr_q' : r ∈ q'.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
      have hrS : r ∈ S := by
        by_contra hnr; exact G.ne_of_adj hyr (hq'first r hr_q' hnr).symm
      have hy'_nw : y' ≠ w := fun h =>
        hpwS y' (hqsub y' (Walk.support_takeUntil_subset_support q hv' (hq'sub y' (Walk.end_mem_support q')))) (by simp [h])
      have hr_T_imp : r ∈ T → False := fun hrT => by
        have hr_q : r ∈ q.support := Walk.support_takeUntil_subset_support q hv' (hq'sub r hr_q')
        have hreq : r = y := hqfirst r hr_q hrT
        have hr_t : r ∈ (q.takeUntil v' hv').support := hq'sub r hr_q'
        have hvy_eq : v' = y := by
          by_cases hvy : v' = y
          · exact hvy
          · have hsp : q.support = (q.takeUntil v' hv').support ++ (q.dropUntil v' hv').support.tail := by
              have hts := congrArg Walk.support (Walk.take_spec q hv')
              rw [Walk.support_append] at hts
              exact hts.symm
            have hyt : y ∈ (q.dropUntil v' hv').support.tail := by
              cases hc : q.dropUntil v' hv' with
              | nil => exact (hvy rfl).elim
              | cons _ rest => simp only [Walk.support_cons, List.tail_cons]; exact Walk.end_mem_support rest
            exact ((List.nodup_append.1 (hsp ▸ hqp.support_nodup)).2.2 y (hreq ▸ hr_t) y hyt rfl).elim
        exact hv'_nS (hvy_eq ▸ hy_in_S)
      rcases hbound r hrS y' hyr.symm with h | h | h | h | h
      · exact (hy' h).elim
      · exact (hy'_nw h).elim
      · exact hr_T_imp (h ▸ by simp [T])
      · exact hr_T_imp (h ▸ by simp [T])
      · exact hr_T_imp (h ▸ by simp [T]))

end Erdos916Proofs
