/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos916Proofs.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Connectivity, `k = 2` Menger Lemmas, and Block-Path Helpers

Self-contained connectivity primitives on vertex sets `S : Set V` / `S : Finset V` (zero subtype
coercion overhead):
* `HasPathIn`, `IsConnectedSet`, `IsTwoConnectedSet`, `IsTwoConnected`, `IsThreeConnected`
* `first_hit_in_set`: truncates any walk to its first hit inside a target finset `T`.
* `partition_of_not_isConnectedSet`: splits a disconnected finset into two nonempty sets with no
  crossing edges.
* `menger_two_paths_to_set_local`: general `k = 2` fan lemma inside a subset `S`!
* `menger_two_paths_to_set`, `path_through_vertex_of_two_connected_set`,
  `two_disjoint_paths_between_pairs`, `cycle_through_two_of_two_connected_set`.
* `ear_preserves_isTwoConnectedSet`, `cycle_isTwoConnectedSet`.
* `block_path_hitting_neighbor`: the 3-connectivity path-rerouting lemma used throughout the
  Watkins–Mesner edge-count analysis.
-/

@[expose] public section

open SimpleGraph

namespace Erdos916Proofs

variable {V : Type*}

/-- There exists a simple path from `u` to `w` in `G` whose vertices all lie in `S`. -/
def HasPathIn (G : SimpleGraph V) (S : Set V) (u w : V) : Prop :=
  ∃ p : G.Walk u w, p.IsPath ∧ ∀ x ∈ p.support, x ∈ S

/-- A vertex subset `S` is connected in `G`. -/
def IsConnectedSet (G : SimpleGraph V) (S : Set V) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ w ∈ S, HasPathIn G S u w

/-- A finite vertex subset `S` is 2-connected in `G`. -/
def IsTwoConnectedSet [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop :=
  3 ≤ S.card ∧ ∀ x ∈ S, IsConnectedSet G ((S.erase x : Finset V) : Set V)

/-- A finite graph `G` is 2-connected. -/
def IsTwoConnected [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ ∀ x : V, IsConnectedSet G ({x}ᶜ : Set V)

/-- A finite graph `G` is 3-connected. -/
def IsThreeConnected [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧ ∀ p q : V, IsConnectedSet G ({p, q}ᶜ : Set V)

lemma HasPathIn.refl {G : SimpleGraph V} {S : Set V} {u : V} (hu : u ∈ S) :
    HasPathIn G S u u :=
  ⟨.nil, Walk.IsPath.nil, by simpa using hu⟩

lemma HasPathIn.symm {G : SimpleGraph V} {S : Set V} {u w : V} (h : HasPathIn G S u w) :
    HasPathIn G S w u := by
  rcases h with ⟨p, hp, hS⟩
  exact ⟨p.reverse, hp.reverse, fun x hx => hS x (by simpa [Walk.support_reverse] using hx)⟩

lemma HasPathIn.of_walk {G : SimpleGraph V} {S : Set V} {u w : V}
    (p : G.Walk u w) (hS : ∀ x ∈ p.support, x ∈ S) : HasPathIn G S u w := by
  classical
  refine ⟨p.toPath.val, p.toPath.property, fun x hx => hS x (Walk.support_toPath_subset_support p hx)⟩

lemma HasPathIn.trans {G : SimpleGraph V} {S : Set V} {u v w : V}
    (h1 : HasPathIn G S u v) (h2 : HasPathIn G S v w) : HasPathIn G S u w := by
  rcases h1 with ⟨p, _, hpS⟩
  rcases h2 with ⟨q, _, hqS⟩
  refine HasPathIn.of_walk (p.append q) (fun x hx => ?_)
  rcases (mem_support_append_iff p q x).1 hx with h | h
  · exact hpS x h
  · exact hqS x h

lemma HasPathIn.mono {G : SimpleGraph V} {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂) {u w : V}
    (h : HasPathIn G S₁ u w) : HasPathIn G S₂ u w := by
  rcases h with ⟨p, hp, hS⟩
  exact ⟨p, hp, fun x hx => hsub (hS x hx)⟩

lemma HasPathIn.of_adj {G : SimpleGraph V} {S : Set V} {u w : V}
    (hadj : G.Adj u w) (hu : u ∈ S) (hw : w ∈ S) : HasPathIn G S u w :=
  HasPathIn.of_walk (.cons hadj .nil) (fun x hx => by
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption)

lemma isTwoConnected_of_isThreeConnected [Fintype V] {G : SimpleGraph V}
    (h : IsThreeConnected G) : IsTwoConnected G := by
  have := h.1
  refine ⟨by omega, fun x => ?_⟩
  have := h.2 x x
  simpa using this

lemma isTwoConnected_iff_isTwoConnectedSet_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsTwoConnected G ↔ IsTwoConnectedSet G Finset.univ := by
  classical
  constructor
  · rintro ⟨hcard, hconn⟩
    refine ⟨by simpa using hcard, fun x _ => ?_⟩
    have hx := hconn x
    have hset : ((Finset.univ.erase x : Finset V) : Set V) = ({x}ᶜ : Set V) := by
      ext y; simp
    rwa [hset]
  · rintro ⟨hcard, hconn⟩
    refine ⟨by simpa using hcard, fun x => ?_⟩
    have hx := hconn x (Finset.mem_univ x)
    have hset : ((Finset.univ.erase x : Finset V) : Set V) = ({x}ᶜ : Set V) := by
      ext y; simp
    rwa [← hset]

lemma isConnected_of_isTwoConnected [Fintype V] {G : SimpleGraph V}
    (h : IsTwoConnected G) : IsConnectedSet G Set.univ := by
  have hne : (Set.univ : Set V).Nonempty := by
    have : 0 < Fintype.card V := by have := h.1; omega
    exact ⟨(Fintype.card_pos_iff.1 this).some, trivial⟩
  refine ⟨hne, fun u _ w _ => ?_⟩
  obtain ⟨z, hz1, hz2⟩ : ∃ z : V, z ≠ u ∧ z ≠ w := by
    classical
    have hpos : (Finset.univ.erase u |>.erase w).Nonempty := by
      apply Finset.card_pos.1
      have := h.1
      have h1 : (Finset.univ.erase u).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      by_cases huw : u = w
      · subst huw; rw [Finset.erase_idem]; omega
      · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm huw, Finset.mem_univ w⟩)]; omega
    rcases hpos with ⟨z, hz⟩
    exact ⟨z, (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1, (Finset.mem_erase.1 hz).1⟩
  exact ((h.2 z).2 u (by simpa using hz1.symm) w (by simpa using hz2.symm)).mono (Set.subset_univ _)

/-- Truncate a walk `p : G.Walk u w` reaching `T` to its first vertex `t ∈ T`. -/
lemma first_hit_in_set {G : SimpleGraph V} {u w : V} (p : G.Walk u w)
    (T : Set V) (hw : w ∈ T) :
    ∃ (t : V) (_ : t ∈ T) (q : G.Walk u t),
      q.IsPath ∧ (∀ x ∈ q.support, x ∈ p.support) ∧ (∀ x ∈ q.support, x ∈ T → x = t) := by
  classical
  induction p with
  | nil =>
    exact ⟨_, hw, .nil, Walk.IsPath.nil, by simp, fun x hx _ => by simpa using hx⟩
  | cons h p ih =>
    rename_i a b c
    by_cases ha : a ∈ T
    · exact ⟨a, ha, .nil, Walk.IsPath.nil, by simp, fun x hx _ => by simpa using hx⟩
    · obtain ⟨t, ht, q, hq, hqsub, hqfirst⟩ := ih hw
      by_cases haq : a ∈ q.support
      · exact ⟨t, ht, q.dropUntil a haq, hq.dropUntil haq,
          fun x hx => List.mem_cons_of_mem a (hqsub x (Walk.support_dropUntil_subset_support q haq hx)),
          fun x hx hxT => hqfirst x (Walk.support_dropUntil_subset_support q haq hx) hxT⟩
      · refine ⟨t, ht, .cons h q, ?_, ?_, ?_⟩
        · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
          exact ⟨haq, hq.support_nodup⟩
        · intro x hx
          simp only [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hxq
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem a (hqsub x hxq)
        · intro x hx hxT
          simp only [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hxq
          · exact (ha hxT).elim
          · exact hqfirst x hxq hxT

/-- Split a disconnected nonempty finite vertex set `S` into two nonempty disjoint subsets with
no edges between them. -/
lemma partition_of_not_isConnectedSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (S : Finset V) (hne : S.Nonempty) (hdisc : ¬ IsConnectedSet G (S : Set V)) :
    ∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  classical
  have ⟨u, hu, w, hw, hno⟩ : ∃ u ∈ S, ∃ w ∈ S, ¬ HasPathIn G (S : Set V) u w := by
    by_contra hall
    push Not at hall
    exact hdisc ⟨hne, fun u hu w hw => hall u hu w hw⟩
  let A : Finset V := S.filter (fun x => HasPathIn G (S : Set V) u x)
  let B : Finset V := S.filter (fun x => ¬ HasPathIn G (S : Set V) u x)
  refine ⟨A, B, ⟨u, by simp [A, hu, HasPathIn.refl hu]⟩, ⟨w, by simp [B, hw, hno]⟩, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x hxA hxB; exact (Finset.mem_filter.1 hxB).2 (Finset.mem_filter.1 hxA).2
  · ext x; simp only [Finset.mem_union, Finset.mem_filter, A, B]; tauto
  · intro a ha b hb hab
    have ha' := Finset.mem_filter.1 ha
    have hb' := Finset.mem_filter.1 hb
    exact hb'.2 (ha'.2.trans (HasPathIn.of_adj hab ha'.1 hb'.1))

/-- Splitting lemma when `G` is not 3-connected: either `G` is disconnected, has a cut-vertex,
or has a 2-vertex cut. -/
lemma exists_cut_of_not_isThreeConnected [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hcard : 4 ≤ Fintype.card V) (hnot : ¬ IsThreeConnected G) :
    (∃ A B : Finset V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = Finset.univ ∧
        ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∨
    (∃ (v : V) (A B : Finset V), A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
        v ∉ A ∧ v ∉ B ∧ A ∪ B = Finset.univ.erase v ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∨
    (∃ (p q : V) (A B : Finset V), p ≠ q ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
        p ∉ A ∧ q ∉ A ∧ p ∉ B ∧ q ∉ B ∧
        A ∪ B = (Finset.univ.erase p).erase q ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) := by
  have ⟨p, q, hdisc⟩ : ∃ p q : V, ¬ IsConnectedSet G ({p, q}ᶜ : Set V) := by
    by_contra hall; push Not at hall; exact hnot ⟨hcard, hall⟩
  let S : Finset V := (Finset.univ.erase p).erase q
  have hS_set : (S : Set V) = ({p, q}ᶜ : Set V) := by
    ext x; simp [S]
  have hS_ne : S.Nonempty := by
    apply Finset.card_pos.1
    by_cases hpq : p = q
    · subst hpq; simp only [S, Finset.erase_idem]
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]; omega
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hpq, Finset.mem_univ q⟩),
        Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ]; omega
  obtain ⟨A, B, hA, hB, hdisj, hunion, hno⟩ :=
    partition_of_not_isConnectedSet G S hS_ne (by rwa [hS_set])
  by_cases hpq : p = q
  · subst hpq
    have hAB : A ∪ B = Finset.univ.erase p := by simpa [S, Finset.erase_idem] using hunion
    have hpA : p ∉ A := fun hm => (Finset.mem_erase.1 (hAB ▸ Finset.mem_union_left B hm)).1 rfl
    have hpB : p ∉ B := fun hm => (Finset.mem_erase.1 (hAB ▸ Finset.mem_union_right A hm)).1 rfl
    exact Or.inr (Or.inl ⟨p, A, B, hA, hB, hdisj, hpA, hpB, hAB, hno⟩)
  · have hpA : p ∉ A := fun hm => by
      have := hunion ▸ Finset.mem_union_left B hm
      simp [S] at this
    have hqA : q ∉ A := fun hm => by
      have := hunion ▸ Finset.mem_union_left B hm
      simp [S] at this
    have hpB : p ∉ B := fun hm => by
      have := hunion ▸ Finset.mem_union_right A hm
      simp [S] at this
    have hqB : q ∉ B := fun hm => by
      have := hunion ▸ Finset.mem_union_right A hm
      simp [S] at this
    exact Or.inr (Or.inr ⟨p, q, A, B, hpq, hA, hB, hdisj, hpA, hqA, hpB, hqB, hunion, hno⟩)

/-- Every vertex in a 2-connected set `S` has at least two distinct neighbors in `S`. -/
lemma exists_two_neighbors_in_two_connected_set [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsTwoConnectedSet G S) {v : V} (hv : v ∈ S) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj v x ∧ G.Adj v y := by
  have hrem_card : 2 ≤ (S.erase v).card := by
    rw [Finset.card_erase_of_mem hv]; have := hS.1; omega
  obtain ⟨u, hu⟩ : (S.erase v).Nonempty := Finset.card_pos.1 (by omega)
  have hconn_v : IsConnectedSet G (S : Set V) := by
    refine ⟨⟨v, hv⟩, fun a ha b hb => ?_⟩
    by_cases h1 : a = v
    · subst h1
      by_cases h2 : b = a
      · subst h2; exact HasPathIn.refl ha
      · have h3 : ((S.erase a).erase b).Nonempty := by
          apply Finset.card_pos.1
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h2, hb⟩)]; omega
        rcases h3 with ⟨c, hc⟩
        have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
        have hca_mem : c ∈ S.erase a := Finset.mem_of_mem_erase hc
        have hconn_c := hS.2 c (Finset.mem_of_mem_erase hca_mem)
        exact (hconn_c.2 a (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hca_mem).1.symm, ha⟩)
          b (Finset.mem_erase.2 ⟨hcb.symm, hb⟩)).mono (by intro z hz; exact Finset.mem_of_mem_erase hz)
    · by_cases h2 : b = v
      · subst h2
        have h3 : ((S.erase b).erase a).Nonempty := by
          apply Finset.card_pos.1
          rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨h1, ha⟩)]; omega
        rcases h3 with ⟨c, hc⟩
        have hca : c ≠ a := (Finset.mem_erase.1 hc).1
        have hcb_mem : c ∈ S.erase b := Finset.mem_of_mem_erase hc
        have hconn_c := hS.2 c (Finset.mem_of_mem_erase hcb_mem)
        exact (hconn_c.2 a (Finset.mem_erase.2 ⟨hca.symm, ha⟩)
          b (Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hcb_mem).1.symm, hb⟩)).mono
            (by intro z hz; exact Finset.mem_of_mem_erase hz)
      · exact (hS.2 v hv).2 a (Finset.mem_erase.2 ⟨h1, ha⟩) b (Finset.mem_erase.2 ⟨h2, hb⟩)
            |>.mono (by intro z hz; exact Finset.mem_of_mem_erase hz)
  have ⟨x, hxS, hvx⟩ : ∃ x ∈ S, G.Adj v x := by
    obtain ⟨p, _, hpS⟩ := hconn_v.2 v hv u (Finset.mem_of_mem_erase hu)
    cases p with
    | nil => exact ((Finset.mem_erase.1 hu).1 rfl).elim
    | cons h _ => exact ⟨_, hpS _ (by simp), h⟩
  have hx_ne : x ≠ v := (G.ne_of_adj hvx).symm
  obtain ⟨w, hw⟩ : ((S.erase v).erase x).Nonempty := by
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hx_ne, hxS⟩)]; omega
  have hw_nv : w ≠ v := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hw)).1
  have hw_nx : w ≠ x := (Finset.mem_erase.1 hw).1
  have hwS : w ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
  obtain ⟨q, _, hqS⟩ := (hS.2 x hxS).2 v (Finset.mem_erase.2 ⟨hx_ne.symm, hv⟩)
    w (Finset.mem_erase.2 ⟨hw_nx, hwS⟩)
  cases q with
  | nil => exact (hw_nv rfl).elim
  | @cons _ y _ h _ =>
    have hy_mem := hqS y (by simp)
    refine ⟨x, hxS, y, Finset.mem_of_mem_erase hy_mem, (Finset.mem_erase.1 hy_mem).1.symm, hvx, h⟩

/-- General local `k = 2` fan lemma: inside a subset `S`, if `s ∈ S \ T`, `T ⊆ S`, `2 ≤ T.card`,
and deleting any single vertex `q ∈ S \ {s}` leaves `s` connected inside `S \ {q}` to some vertex
of `T \ {q}`, then there exist two paths in `S` from `s` to distinct vertices `t₁, t₂ ∈ T`
meeting only at `s` and meeting `T` only at their endpoints. -/
lemma menger_two_paths_to_set_local [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {s : V} (hs : s ∈ S) (hTS : T ⊆ S) (hsT : s ∉ T) (hT2 : 2 ≤ T.card)
    (hreach : ∀ q ∈ S, q ≠ s → ∃ t ∈ T, t ≠ q ∧ HasPathIn G ((S.erase q : Finset V) : Set V) s t) :
    ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧
      ∃ (p₁ : G.Walk s t₁) (p₂ : G.Walk s t₂),
        p₁.IsPath ∧ p₂.IsPath ∧
        (∀ x ∈ p₁.support, x ∈ S) ∧ (∀ x ∈ p₂.support, x ∈ S) ∧
        (∀ x ∈ p₁.support, x ∈ T → x = t₁) ∧ (∀ x ∈ p₂.support, x ∈ T → x = t₂) ∧
        (∀ x ∈ p₁.support, x ∈ p₂.support → x = s) := by
  have aux : ∀ d : ℕ, ∀ s' ∈ S, s' ∉ T →
      (∀ q ∈ S, q ≠ s' → ∃ t ∈ T, t ≠ q ∧ HasPathIn G ((S.erase q : Finset V) : Set V) s' t) →
      (∃ t ∈ T, ∃ p : G.Walk s' t, p.IsPath ∧ p.length ≤ d ∧ ∀ x ∈ p.support, x ∈ S) →
      ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧
        ∃ (p₁ : G.Walk s' t₁) (p₂ : G.Walk s' t₂),
          p₁.IsPath ∧ p₂.IsPath ∧
          (∀ x ∈ p₁.support, x ∈ S) ∧ (∀ x ∈ p₂.support, x ∈ S) ∧
          (∀ x ∈ p₁.support, x ∈ T → x = t₁) ∧ (∀ x ∈ p₂.support, x ∈ T → x = t₂) ∧
          (∀ x ∈ p₁.support, x ∈ p₂.support → x = s') := by
    intro d
    induction d with
    | zero =>
      intro s' _ hs'T _ ⟨t, ht, p, _, hlen, _⟩
      have : p.length = 0 := by omega
      have hst : s' = t := Walk.eq_of_length_eq_zero this
      exact (hs'T (hst ▸ ht)).elim
    | succ d ih =>
      intro s' hs' hs'T hreach' ⟨t₀, ht₀, p, hp, hlen, hpS⟩
      cases p with
      | nil => exact (hs'T ht₀).elim
      | cons h_su p_rest =>
        rename_i u
        have huS : u ∈ S := hpS u (by simp)
        by_cases huT : u ∈ T
        · -- Base step: `s'` has a neighbor `u ∈ T`
          obtain ⟨t', ht', ht'u, ⟨q, _, hqS⟩⟩ := hreach' u huS (G.ne_of_adj h_su).symm
          obtain ⟨t₂, ht₂, q', hq'_path, hq'_sub, hq'_first⟩ :=
            first_hit_in_set q (T : Set V) ht'
          have hq'_in : ∀ x ∈ q'.support, x ∈ S ∧ x ≠ u := fun x hx => by
            have := hqS x (hq'_sub x hx)
            exact ⟨Finset.mem_of_mem_erase this, (Finset.mem_erase.1 this).1⟩
          have hu_ne_t₂ : u ≠ t₂ := fun heq => (hq'_in t₂ (Walk.end_mem_support q')).2 heq.symm
          refine ⟨u, huT, t₂, ht₂, hu_ne_t₂, .cons h_su .nil, q', ?_, hq'_path, ?_, ?_, ?_, hq'_first, ?_⟩
          · rw [Walk.isPath_def]; simp [G.ne_of_adj h_su]
          · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
          · intro x hx; exact (hq'_in x hx).1
          · intro x hx hxT; simp at hx; rcases hx with rfl | rfl; exact (hs'T hxT).elim; rfl
          · intro x hxu hxq; simp at hxu; rcases hxu with rfl | rfl
            · rfl
            · exact ((hq'_in x hxq).2 rfl).elim
        · -- Inductive step: `u ∉ T` has distance `≤ d` to `T`
          have hp_rest_len : p_rest.length ≤ d := by simp at hlen; omega
          have hreach_u : ∀ q ∈ S, q ≠ u →
              ∃ t ∈ T, t ≠ q ∧ HasPathIn G ((S.erase q : Finset V) : Set V) u t := by
            intro q hqS hqu
            by_cases hqs : q = s'
            · subst q
              -- Use `first_hit`/restriction on `p_rest`, which avoids `s'` since `p` is a path.
              refine ⟨t₀, ht₀, fun heq => hs'T (heq ▸ ht₀), ?_⟩
              refine HasPathIn.of_walk p_rest (fun x hx => ?_)
              have hxS : x ∈ S := hpS x (List.mem_cons_of_mem s' hx)
              have hxs : x ≠ s' := fun heq => by
                have hnd := hp.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxs, hxS⟩
            · obtain ⟨t, ht, htq, hpath⟩ := hreach' q hqS hqs
              have hs_mem : s' ∈ ((S.erase q : Finset V) : Set V) :=
                Finset.mem_erase.2 ⟨Ne.symm hqs, hs'⟩
              have hu_mem : u ∈ ((S.erase q : Finset V) : Set V) :=
                Finset.mem_erase.2 ⟨Ne.symm hqu, huS⟩
              exact ⟨t, ht, htq, (HasPathIn.of_adj h_su.symm hu_mem hs_mem).trans hpath⟩
          have hp_rest_path : p_rest.IsPath :=
            (Walk.isPath_def _).2 (List.nodup_cons.1 hp.support_nodup).2
          obtain ⟨t₁, ht₁, t₂, ht₂, ht12, r₁, r₂, hr₁, hr₂, hr₁S, hr₂S, hr₁T, hr₂T, hr12⟩ :=
            ih u huS huT hreach_u ⟨t₀, ht₀, p_rest, hp_rest_path, hp_rest_len,
              fun x hx => hpS x (List.mem_cons_of_mem s' hx)⟩
          -- Route from `s'` avoiding `u` to `T ∪ r₁.support ∪ r₂.support`
          obtain ⟨t_ext, ht_ext, _, ⟨w, _, hwS⟩⟩ := hreach' u huS (G.ne_of_adj h_su).symm
          let U : Set V := {x | x ∈ T ∨ x ∈ r₁.support ∨ x ∈ r₂.support}
          obtain ⟨z, hzU, q, hq_path, hq_sub, hq_first⟩ :=
            first_hit_in_set w U (Or.inl ht_ext)
          have hq_in : ∀ x ∈ q.support, x ∈ S ∧ x ≠ u := fun x hx => by
            have := hwS x (hq_sub x hx)
            exact ⟨Finset.mem_of_mem_erase this, (Finset.mem_erase.1 this).1⟩
          have hq_nT : ∀ x ∈ q.support, x ∈ T → x = z := fun x hx hxT =>
            hq_first x hx (Or.inl hxT)
          by_cases hsr1 : s' ∈ r₁.support
          · -- `s'` lies on `r₁`: take `r₁.takeUntil s'` reversed (to `t₁`)? Wait: `r₁.dropUntil s'`!
            have hs_nu : s' ≠ u := G.ne_of_adj h_su
            refine ⟨t₁, ht₁, t₂, ht₂, ht12, r₁.dropUntil s' hsr1, .cons h_su r₂,
              hr₁.dropUntil hsr1, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
              refine ⟨fun hsr2 => hs_nu (hr12 s' hsr1 hsr2), hr₂.support_nodup⟩
            · intro x hx; exact hr₁S x (Walk.support_dropUntil_subset_support r₁ hsr1 hx)
            · intro x hx; simp at hx; rcases hx with rfl | hx2; exact hs'; exact hr₂S x hx2
            · intro x hx hxT; exact hr₁T x (Walk.support_dropUntil_subset_support r₁ hsr1 hx) hxT
            · intro x hx hxT; simp at hx; rcases hx with rfl | hx2
              · exact (hs'T hxT).elim
              · exact hr₂T x hx2 hxT
            · intro x hx1 hx2
              simp at hx2
              rcases hx2 with rfl | hx2'
              · rfl
              · have hxu := hr12 x (Walk.support_dropUntil_subset_support r₁ hsr1 hx1) hx2'
                subst x
                have hnot : u ∉ (r₁.dropUntil s' hsr1).support := by
                  have hsplit := Walk.take_spec r₁ hsr1
                  have hr1_nd := hr₁.support_nodup
                  rw [← hsplit, Walk.support_append, List.nodup_append] at hr1_nd
                  intro hum
                  have hsu_ne : u ≠ s' := hs_nu.symm
                  have htail : u ∈ (r₁.dropUntil s' hsr1).support.tail := by
                    cases hc : r₁.dropUntil s' hsr1 with
                    | nil => simp [hc] at hum; exact (hsu_ne hum).elim
                    | cons _ _ =>
                      rw [hc, Walk.support_cons, List.mem_cons] at hum
                      rcases hum with h1 | h2
                      · exact (hsu_ne h1).elim
                      · simpa [hc] using h2
                  exact hr1_nd.2.2 u (Walk.start_mem_support _) u htail rfl
                exact (hnot hx1).elim
          · by_cases hsr2 : s' ∈ r₂.support
            · have hs_nu : s' ≠ u := G.ne_of_adj h_su
              refine ⟨t₂, ht₂, t₁, ht₁, ht12.symm, r₂.dropUntil s' hsr2, .cons h_su r₁,
                hr₂.dropUntil hsr2, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
                refine ⟨hsr1, hr₁.support_nodup⟩
              · intro x hx; exact hr₂S x (Walk.support_dropUntil_subset_support r₂ hsr2 hx)
              · intro x hx; simp at hx; rcases hx with rfl | hx1; exact hs'; exact hr₁S x hx1
              · intro x hx hxT; exact hr₂T x (Walk.support_dropUntil_subset_support r₂ hsr2 hx) hxT
              · intro x hx hxT; simp at hx; rcases hx with rfl | hx1
                · exact (hs'T hxT).elim
                · exact hr₁T x hx1 hxT
              · intro x hx2 hx1
                simp at hx1
                rcases hx1 with rfl | hx1'
                · rfl
                · have hxu := hr12 x hx1' (Walk.support_dropUntil_subset_support r₂ hsr2 hx2)
                  subst x
                  have hnot : u ∉ (r₂.dropUntil s' hsr2).support := by
                    have hsplit := Walk.take_spec r₂ hsr2
                    have hr2_nd := hr₂.support_nodup
                    rw [← hsplit, Walk.support_append, List.nodup_append] at hr2_nd
                    intro hum
                    have hsu_ne : u ≠ s' := hs_nu.symm
                    have htail : u ∈ (r₂.dropUntil s' hsr2).support.tail := by
                      cases hc : r₂.dropUntil s' hsr2 with
                      | nil => simp [hc] at hum; exact (hsu_ne hum).elim
                      | cons _ _ =>
                        rw [hc, Walk.support_cons, List.mem_cons] at hum
                        rcases hum with h1 | h2
                        · exact (hsu_ne h1).elim
                        · simpa [hc] using h2
                    exact hr2_nd.2.2 u (Walk.start_mem_support _) u htail rfl
                  exact (hnot hx2).elim
            · -- `s' ∉ r₁.support` and `s' ∉ r₂.support`! Now case-split on `z ∈ U`!
              rcases hzU with hzT | hzr1 | hzr2
              · by_cases hzt1 : z = t₁
                · subst hzt1
                  refine ⟨z, hzT, t₂, ht₂, ht12, q, .cons h_su r₂, hq_path, ?_, ?_, ?_, hq_nT, ?_, ?_⟩
                  · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
                    exact ⟨hsr2, hr₂.support_nodup⟩
                  · intro x hx; exact (hq_in x hx).1
                  · intro x hx; simp at hx; rcases hx with rfl | hx2; exact hs'; exact hr₂S x hx2
                  · intro x hx hxT; simp at hx; rcases hx with rfl | hx2
                    · exact (hs'T hxT).elim
                    · exact hr₂T x hx2 hxT
                  · intro x hxq hx2
                    simp at hx2
                    rcases hx2 with rfl | hx2'
                    · rfl
                    · have hxz := hq_first x hxq (Or.inr (Or.inr hx2'))
                      subst x
                      exact (ht12 (hr₂T z hx2' hzT)).elim
                · refine ⟨z, hzT, t₁, ht₁, hzt1, q, .cons h_su r₁, hq_path, ?_, ?_, ?_, hq_nT, ?_, ?_⟩
                  · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
                    exact ⟨hsr1, hr₁.support_nodup⟩
                  · intro x hx; exact (hq_in x hx).1
                  · intro x hx; simp at hx; rcases hx with rfl | hx1; exact hs'; exact hr₁S x hx1
                  · intro x hx hxT; simp at hx; rcases hx with rfl | hx1
                    · exact (hs'T hxT).elim
                    · exact hr₁T x hx1 hxT
                  · intro x hxq hx1
                    simp at hx1
                    rcases hx1 with rfl | hx1'
                    · rfl
                    · have hxz := hq_first x hxq (Or.inr (Or.inl hx1'))
                      subst x
                      exact (hzt1 (hr₁T z hx1' hzT)).elim
              · -- `z ∈ r₁.support` (and `z ≠ u` since `u ∉ q.support`)
                let p₁ : G.Walk s' t₁ := q.append (r₁.dropUntil z hzr1)
                have hp₁ : p₁.IsPath := isPath_append_of_inter hq_path (hr₁.dropUntil hzr1)
                  (fun x hxq hxr => hq_first x hxq (Or.inr (Or.inl (Walk.support_dropUntil_subset_support r₁ hzr1 hxr))))
                refine ⟨t₁, ht₁, t₂, ht₂, ht12, p₁, .cons h_su r₂, hp₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
                  exact ⟨hsr2, hr₂.support_nodup⟩
                · intro x hx
                  rcases (mem_support_append_iff q _ x).1 hx with h1 | h2
                  · exact (hq_in x h1).1
                  · exact hr₁S x (Walk.support_dropUntil_subset_support r₁ hzr1 h2)
                · intro x hx; simp at hx; rcases hx with rfl | hx2; exact hs'; exact hr₂S x hx2
                · intro x hx hxT
                  rcases (mem_support_append_iff q _ x).1 hx with h1 | h2
                  · have hxz := hq_nT x h1 hxT; subst x; exact hr₁T z hzr1 hxT
                  · exact hr₁T x (Walk.support_dropUntil_subset_support r₁ hzr1 h2) hxT
                · intro x hx hxT; simp at hx; rcases hx with rfl | hx2
                  · exact (hs'T hxT).elim
                  · exact hr₂T x hx2 hxT
                · intro x hx1 hx2
                  simp at hx2
                  rcases hx2 with rfl | hx2'
                  · rfl
                  · rcases (mem_support_append_iff q _ x).1 hx1 with hq1 | hr1d
                    · have hxz := hq_first x hq1 (Or.inr (Or.inr hx2'))
                      subst x
                      have hzu : z = u := hr12 z hzr1 hx2'
                      exact ((hq_in z (Walk.end_mem_support q)).2 hzu).elim
                    · have hxu : x = u := hr12 x (Walk.support_dropUntil_subset_support r₁ hzr1 hr1d) hx2'
                      subst x
                      have hnd := hr₁.support_nodup
                      rw [← Walk.take_spec r₁ hzr1, Walk.support_append, List.nodup_append] at hnd
                      have hzu : z ≠ u := (hq_in z (Walk.end_mem_support q)).2
                      have htail : u ∈ (r₁.dropUntil z hzr1).support.tail := by
                        cases hc : r₁.dropUntil z hzr1 with
                        | nil => simp [hc] at hr1d; exact (hzu hr1d.symm).elim
                        | cons _ _ =>
                          rw [hc, Walk.support_cons, List.mem_cons] at hr1d
                          rcases hr1d with h1 | h2
                          · exact (hzu h1.symm).elim
                          · simpa [hc] using h2
                      exact (hnd.2.2 u (Walk.start_mem_support _) u htail rfl).elim
              · -- `z ∈ r₂.support` (symmetric!)
                let p₁ : G.Walk s' t₂ := q.append (r₂.dropUntil z hzr2)
                have hp₁ : p₁.IsPath := isPath_append_of_inter hq_path (hr₂.dropUntil hzr2)
                  (fun x hxq hxr => hq_first x hxq (Or.inr (Or.inr (Walk.support_dropUntil_subset_support r₂ hzr2 hxr))))
                refine ⟨t₂, ht₂, t₁, ht₁, ht12.symm, p₁, .cons h_su r₁, hp₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
                  exact ⟨hsr1, hr₁.support_nodup⟩
                · intro x hx
                  rcases (mem_support_append_iff q _ x).1 hx with h1 | h2
                  · exact (hq_in x h1).1
                  · exact hr₂S x (Walk.support_dropUntil_subset_support r₂ hzr2 h2)
                · intro x hx; simp at hx; rcases hx with rfl | hx1; exact hs'; exact hr₁S x hx1
                · intro x hx hxT
                  rcases (mem_support_append_iff q _ x).1 hx with h1 | h2
                  · have hxz := hq_nT x h1 hxT; subst x; exact hr₂T z hzr2 hxT
                  · exact hr₂T x (Walk.support_dropUntil_subset_support r₂ hzr2 h2) hxT
                · intro x hx hxT; simp at hx; rcases hx with rfl | hx1
                  · exact (hs'T hxT).elim
                  · exact hr₁T x hx1 hxT
                · intro x hx1 hx2
                  simp at hx2
                  rcases hx2 with rfl | hx1'
                  · rfl
                  · rcases (mem_support_append_iff q _ x).1 hx1 with hq1 | hr2d
                    · have hxz := hq_first x hq1 (Or.inr (Or.inl hx1'))
                      subst x
                      have hzu : z = u := hr12 z hx1' hzr2
                      exact ((hq_in z (Walk.end_mem_support q)).2 hzu).elim
                    · have hxu : x = u := hr12 x hx1' (Walk.support_dropUntil_subset_support r₂ hzr2 hr2d)
                      subst x
                      have hnd := hr₂.support_nodup
                      rw [← Walk.take_spec r₂ hzr2, Walk.support_append, List.nodup_append] at hnd
                      have hzu : z ≠ u := (hq_in z (Walk.end_mem_support q)).2
                      have htail : u ∈ (r₂.dropUntil z hzr2).support.tail := by
                        cases hc : r₂.dropUntil z hzr2 with
                        | nil => simp [hc] at hr2d; exact (hzu hr2d.symm).elim
                        | cons _ _ =>
                          rw [hc, Walk.support_cons, List.mem_cons] at hr2d
                          rcases hr2d with h1 | h2
                          · exact (hzu h1.symm).elim
                          · simpa [hc] using h2
                      exact (hnd.2.2 u (Walk.start_mem_support _) u htail rfl).elim
  obtain ⟨q₀, hq₀T⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨t₀, ht₀, _, ⟨p₀, hp₀, hp₀S⟩⟩ :=
    hreach q₀ (hTS hq₀T) (fun heq => hsT (heq ▸ hq₀T))
  exact aux p₀.length s hs hsT hreach
    ⟨t₀, ht₀, p₀, hp₀, le_rfl, fun x hx => Finset.mem_of_mem_erase (hp₀S x hx)⟩

/-- `k = 2` fan lemma in a 2-connected vertex set `S`. -/
lemma menger_two_paths_to_set [DecidableEq V] {G : SimpleGraph V} {S T : Finset V}
    {s : V} (hS : IsTwoConnectedSet G S) (hs : s ∈ S) (hTS : T ⊆ S) (hsT : s ∉ T)
    (hT2 : 2 ≤ T.card) :
    ∃ t₁ ∈ T, ∃ t₂ ∈ T, t₁ ≠ t₂ ∧
      ∃ (p₁ : G.Walk s t₁) (p₂ : G.Walk s t₂),
        p₁.IsPath ∧ p₂.IsPath ∧
        (∀ x ∈ p₁.support, x ∈ S) ∧ (∀ x ∈ p₂.support, x ∈ S) ∧
        (∀ x ∈ p₁.support, x ∈ T → x = t₁) ∧ (∀ x ∈ p₂.support, x ∈ T → x = t₂) ∧
        (∀ x ∈ p₁.support, x ∈ p₂.support → x = s) := by
  refine menger_two_paths_to_set_local hs hTS hsT hT2 (fun q hqS hqs => ?_)
  have ⟨t, htT, htq⟩ : ∃ t ∈ T, t ≠ q := by
    by_cases hqT : q ∈ T
    · have : (T.erase q).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hqT]; omega)
      rcases this with ⟨t, ht⟩
      exact ⟨t, Finset.mem_of_mem_erase ht, (Finset.mem_erase.1 ht).1⟩
    · rcases Finset.card_pos.1 (by omega : 0 < T.card) with ⟨t, ht⟩
      exact ⟨t, ht, fun heq => hqT (heq ▸ ht)⟩
  refine ⟨t, htT, htq, (hS.2 q hqS).2 s (Finset.mem_erase.2 ⟨hqs.symm, hs⟩)
    t (Finset.mem_erase.2 ⟨htq, hTS htT⟩)⟩

/-- In a 2-connected set `S`, for any three pairwise distinct vertices `a, b, c ∈ S`, there is a
simple path in `S` from `a` to `b` passing through `c`. -/
lemma path_through_vertex_of_two_connected_set [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsTwoConnectedSet G S) {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : G.Walk a b, p.IsPath ∧ c ∈ p.support ∧ ∀ x ∈ p.support, x ∈ S := by
  let T : Finset V := {a, b}
  have hTS : T ⊆ S := by intro x hx; simp [T] at hx; rcases hx with rfl | rfl <;> assumption
  have hcT : c ∉ T := by simp [T, hac.symm, hbc.symm]
  have hT2 : 2 ≤ T.card := by simp [T, hab]
  obtain ⟨t₁, ht₁, t₂, ht₂, ht12, p₁, p₂, hp₁, hp₂, hp₁S, hp₂S, _, _, h12⟩ :=
    menger_two_paths_to_set hS hc hTS hcT hT2
  simp [T] at ht₁ ht₂
  rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
  · exact (ht12 rfl).elim
  · refine ⟨p₁.reverse.append p₂, ?_, ?_, ?_⟩
    · exact isPath_append_of_inter hp₁.reverse hp₂ (fun x hx1 hx2 =>
        h12 x (by simpa [Walk.support_reverse] using hx1) hx2)
    · exact (mem_support_append_iff _ _ c).2 (Or.inr (Walk.start_mem_support p₂))
    · intro x hx
      rcases (mem_support_append_iff _ _ x).1 hx with h1 | h2
      · exact hp₁S x (by simpa [Walk.support_reverse] using h1)
      · exact hp₂S x h2
  · refine ⟨p₂.reverse.append p₁, ?_, ?_, ?_⟩
    · exact isPath_append_of_inter hp₂.reverse hp₁ (fun x hx2 hx1 =>
        h12 x hx1 (by simpa [Walk.support_reverse] using hx2))
    · exact (mem_support_append_iff _ _ c).2 (Or.inr (Walk.start_mem_support p₁))
    · intro x hx
      rcases (mem_support_append_iff _ _ x).1 hx with h2 | h1
      · exact hp₂S x (by simpa [Walk.support_reverse] using h2)
      · exact hp₁S x h1
  · exact (ht12 rfl).elim

/-- In a 2-connected set `S`, given two pairs `a₁ ≠ a₂` and `b₁ ≠ b₂` in `S`, there exist two
vertex-disjoint paths in `S` pairing `{a₁, a₂}` with `{b₁, b₂}`. -/
lemma two_disjoint_paths_between_pairs [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsTwoConnectedSet G S) {a₁ a₂ b₁ b₂ : V}
    (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) (hb₁ : b₁ ∈ S) (hb₂ : b₂ ∈ S)
    (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    (∃ (p₁ : G.Walk a₁ b₁) (p₂ : G.Walk a₂ b₂),
      p₁.IsPath ∧ p₂.IsPath ∧ (∀ x ∈ p₁.support, x ∈ S) ∧ (∀ x ∈ p₂.support, x ∈ S) ∧
      (∀ x ∈ p₁.support, x ∉ p₂.support)) ∨
    (∃ (p₁ : G.Walk a₁ b₂) (p₂ : G.Walk a₂ b₁),
      p₁.IsPath ∧ p₂.IsPath ∧ (∀ x ∈ p₁.support, x ∈ S) ∧ (∀ x ∈ p₂.support, x ∈ S) ∧
      (∀ x ∈ p₁.support, x ∉ p₂.support)) := by
  by_cases h11 : a₁ = b₁
  · subst h11
    obtain ⟨p₂, hp₂, hp₂S⟩ := (hS.2 a₁ ha₁).2 a₂ (Finset.mem_erase.2 ⟨ha.symm, ha₂⟩)
      b₂ (Finset.mem_erase.2 ⟨hb.symm, hb₂⟩)
    exact Or.inl ⟨.nil, p₂, Walk.IsPath.nil, hp₂, by simpa using ha₁,
      fun x hx => Finset.mem_of_mem_erase (hp₂S x hx),
      fun x hx1 hx2 => by
        simp only [Walk.support_nil, List.mem_singleton] at hx1; subst hx1
        exact (Finset.mem_erase.1 (hp₂S _ hx2)).1 rfl⟩
  by_cases h12 : a₁ = b₂
  · subst h12
    obtain ⟨p₂, hp₂, hp₂S⟩ := (hS.2 a₁ ha₁).2 a₂ (Finset.mem_erase.2 ⟨ha.symm, ha₂⟩)
      b₁ (Finset.mem_erase.2 ⟨hb, hb₁⟩)
    exact Or.inr ⟨.nil, p₂, Walk.IsPath.nil, hp₂, by simpa using ha₁,
      fun x hx => Finset.mem_of_mem_erase (hp₂S x hx),
      fun x hx1 hx2 => by
        simp only [Walk.support_nil, List.mem_singleton] at hx1; subst hx1
        exact (Finset.mem_erase.1 (hp₂S _ hx2)).1 rfl⟩
  by_cases h21 : a₂ = b₁
  · subst h21
    obtain ⟨p₁, hp₁, hp₁S⟩ := (hS.2 a₂ ha₂).2 a₁ (Finset.mem_erase.2 ⟨ha, ha₁⟩)
      b₂ (Finset.mem_erase.2 ⟨hb.symm, hb₂⟩)
    exact Or.inr ⟨p₁, .nil, hp₁, Walk.IsPath.nil,
      fun x hx => Finset.mem_of_mem_erase (hp₁S x hx), by simpa using ha₂,
      fun x hx1 hx2 => by
        simp only [Walk.support_nil, List.mem_singleton] at hx2; subst hx2
        exact (Finset.mem_erase.1 (hp₁S _ hx1)).1 rfl⟩
  by_cases h22 : a₂ = b₂
  · subst h22
    obtain ⟨p₁, hp₁, hp₁S⟩ := (hS.2 a₂ ha₂).2 a₁ (Finset.mem_erase.2 ⟨ha, ha₁⟩)
      b₁ (Finset.mem_erase.2 ⟨hb, hb₁⟩)
    exact Or.inl ⟨p₁, .nil, hp₁, Walk.IsPath.nil,
      fun x hx => Finset.mem_of_mem_erase (hp₁S x hx), by simpa using ha₂,
      fun x hx1 hx2 => by
        simp only [Walk.support_nil, List.mem_singleton] at hx2; subst hx2
        exact (Finset.mem_erase.1 (hp₁S _ hx1)).1 rfl⟩
  -- Disjoint pairs: add apex `none` adjacent to `some a₁, some a₂` and run `menger_two_paths_to_set`
  let Gp : SimpleGraph (Option V) := addApex G a₁ a₂ a₁
  let Sp : Finset (Option V) := insert none (S.image some)
  let Tp : Finset (Option V) := {some b₁, some b₂}
  have hTpSp : Tp ⊆ Sp := by
    intro x hx; simp [Tp] at hx; rcases hx with rfl | rfl <;> simp [Sp, hb₁, hb₂]
  have hnone_nT : none ∉ Tp := by simp [Tp]
  have hTp2 : 2 ≤ Tp.card := by simp [Tp, hb]
  have hreach : ∀ q ∈ Sp, q ≠ none →
      ∃ t ∈ Tp, t ≠ q ∧ HasPathIn Gp ((Sp.erase q : Finset (Option V)) : Set (Option V)) none t := by
    intro q hqSp hqn
    cases q with
    | none => exact (hqn rfl).elim
    | some y =>
      have hyS : y ∈ S := by simpa [Sp] using hqSp
      have ⟨t, htT, hty⟩ : ∃ t ∈ ({b₁, b₂} : Finset V), t ≠ y := by
        by_cases h : y ∈ ({b₁, b₂} : Finset V)
        · rcases Finset.card_pos.1 (by rw [Finset.card_erase_of_mem h]; simp [hb]) with ⟨t, ht⟩
          exact ⟨t, Finset.mem_of_mem_erase ht, (Finset.mem_erase.1 ht).1⟩
        · exact ⟨b₁, by simp, fun heq => h (heq ▸ by simp)⟩
      have htS : t ∈ S := by simp at htT; rcases htT with rfl | rfl <;> assumption
      have ⟨ai, haiS, hai_eq, hai_ny⟩ : ∃ ai ∈ S, (ai = a₁ ∨ ai = a₂) ∧ ai ≠ y := by
        by_cases h : y = a₁
        · exact ⟨a₂, ha₂, Or.inr rfl, h ▸ ha.symm⟩
        · exact ⟨a₁, ha₁, Or.inl rfl, Ne.symm h⟩
      have hconn := (hS.2 y hyS).2 ai (Finset.mem_erase.2 ⟨hai_ny, haiS⟩)
        t (Finset.mem_erase.2 ⟨hty, htS⟩)
      rcases hconn with ⟨pw, _, hpwS⟩
      have hmap_path : HasPathIn Gp ((Sp.erase (some y) : Finset (Option V)) : Set (Option V))
          (some ai) (some t) := by
        let hom : G →g Gp := ⟨some, fun h => h⟩
        refine HasPathIn.of_walk (pw.map hom) (fun z hz => ?_)
        rw [Walk.support_map, List.mem_map] at hz
        rcases hz with ⟨w, hw, rfl⟩
        have hw' := hpwS w hw
        exact Finset.mem_erase.2 ⟨fun heq => (Finset.mem_erase.1 hw').1 (Option.some.inj heq),
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_of_mem_erase hw'))⟩
      have hna : Gp.Adj none (some ai) := by
        rcases hai_eq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      refine ⟨some t, by simp [Tp]; simpa using htT, fun heq => hty (Option.some.inj heq), ?_⟩
      refine (HasPathIn.of_adj hna (Finset.mem_erase.2 ⟨by simp, by simp⟩)
        (Finset.mem_erase.2 ⟨fun heq => hai_ny (Option.some.inj heq),
          Finset.mem_insert_of_mem (Finset.mem_image_of_mem some haiS)⟩)).trans hmap_path
  obtain ⟨ot₁, hot₁, ot₂, hot₂, hot12, qp₁, qp₂, hqp₁, hqp₂, hqp₁S, hqp₂S, _, _, hqp12⟩ :=
    menger_two_paths_to_set_local (by simp [Sp]) hTpSp hnone_nT hTp2 hreach
  -- Peel off the first step from `none` on both paths
  cases qp₁ with
  | nil => simp [Tp] at hot₁
  | @cons _ ox₁ _ hn₁ rest₁ =>
    cases ox₁ with
    | none => exact (Gp.loopless.irrefl none hn₁).elim
    | some x₁ =>
      cases qp₂ with
      | nil => simp [Tp] at hot₂
      | @cons _ ox₂ _ hn₂ rest₂ =>
        cases ox₂ with
        | none => exact (Gp.loopless.irrefl none hn₂).elim
        | some x₂ =>
          have hx12 : x₁ ≠ x₂ := fun heq => by
            subst heq
            have := hqp12 (some x₁) (by simp) (by simp)
            simp at this
          have hnn₁ : none ∉ rest₁.support := (List.nodup_cons.1 hqp₁.support_nodup).1
          have hnn₂ : none ∉ rest₂.support := (List.nodup_cons.1 hqp₂.support_nodup).1
          have hres_disj : ∀ z ∈ rest₁.support, z ∉ rest₂.support := fun z hz1 hz2 => by
            have := hqp12 z (List.mem_cons_of_mem none hz1) (List.mem_cons_of_mem none hz2)
            exact hnn₁ (this ▸ hz1)
          have hr₁_path : rest₁.IsPath := (Walk.isPath_def _).2 (List.nodup_cons.1 hqp₁.support_nodup).2
          have hr₂_path : rest₂.IsPath := (Walk.isPath_def _).2 (List.nodup_cons.1 hqp₂.support_nodup).2
          have hx₁_pair : x₁ = a₁ ∨ x₁ = a₂ := by
            change x₁ = a₁ ∨ x₁ = a₂ ∨ x₁ = a₁ at hn₁; tauto
          have hx₂_pair : x₂ = a₁ ∨ x₂ = a₂ := by
            change x₂ = a₁ ∨ x₂ = a₂ ∨ x₂ = a₁ at hn₂; tauto
          have h_drop : ∀ {x y : V} (r : Gp.Walk (some x) (some y)),
              none ∉ r.support → r.IsPath →
              (∀ z ∈ r.support, z ∈ Sp) →
              ∃ p : G.Walk x y, p.IsPath ∧ (∀ w ∈ p.support, w ∈ S) ∧
                (∀ w ∈ p.support, some w ∈ r.support) := by
            intro x y r hnn hr hS'
            obtain ⟨p, hps, _, _, hpp, _⟩ := exists_dropNoneWalk (fun _ _ h => h) r hnn
            refine ⟨p, hpp hr, fun w hw => ?_, fun w hw => by rw [← hps]; exact List.mem_map_of_mem hw⟩
            have hmem : some w ∈ Sp := hS' (some w) (by rw [← hps]; exact List.mem_map_of_mem hw)
            simpa [Sp] using hmem
          simp only [Tp, Finset.mem_insert, Finset.mem_singleton] at hot₁ hot₂
          rcases hot₁ with rfl | rfl <;> rcases hot₂ with rfl | rfl
          · exact (hot12 rfl).elim
          · obtain ⟨p₁, hp₁, hp₁S, hp₁M⟩ := h_drop rest₁ hnn₁ hr₁_path
              (fun z hz => hqp₁S z (List.mem_cons_of_mem none hz))
            obtain ⟨p₂, hp₂, hp₂S, hp₂M⟩ := h_drop rest₂ hnn₂ hr₂_path
              (fun z hz => hqp₂S z (List.mem_cons_of_mem none hz))
            rcases hx₁_pair with rfl | rfl <;> rcases hx₂_pair with rfl | rfl
            · exact (hx12 rfl).elim
            · exact Or.inl ⟨p₁, p₂, hp₁, hp₂, hp₁S, hp₂S,
                fun w hw1 hw2 => hres_disj (some w) (hp₁M w hw1) (hp₂M w hw2)⟩
            · exact Or.inr ⟨p₂, p₁, hp₂, hp₁, hp₂S, hp₁S,
                fun w hw2 hw1 => hres_disj (some w) (hp₁M w hw1) (hp₂M w hw2)⟩
            · exact (hx12 rfl).elim
          · obtain ⟨p₁, hp₁, hp₁S, hp₁M⟩ := h_drop rest₁ hnn₁ hr₁_path
              (fun z hz => hqp₁S z (List.mem_cons_of_mem none hz))
            obtain ⟨p₂, hp₂, hp₂S, hp₂M⟩ := h_drop rest₂ hnn₂ hr₂_path
              (fun z hz => hqp₂S z (List.mem_cons_of_mem none hz))
            rcases hx₁_pair with rfl | rfl <;> rcases hx₂_pair with rfl | rfl
            · exact (hx12 rfl).elim
            · exact Or.inr ⟨p₁, p₂, hp₁, hp₂, hp₁S, hp₂S,
                fun w hw1 hw2 => hres_disj (some w) (hp₁M w hw1) (hp₂M w hw2)⟩
            · exact Or.inl ⟨p₂, p₁, hp₂, hp₁, hp₂S, hp₁S,
                fun w hw2 hw1 => hres_disj (some w) (hp₁M w hw1) (hp₂M w hw2)⟩
            · exact (hx12 rfl).elim
          · exact (hot12 rfl).elim

/-- In a 2-connected set `S`, any two distinct vertices `a, b ∈ S` lie on a common cycle in `S`. -/
lemma cycle_through_two_of_two_connected_set [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    (hS : IsTwoConnectedSet G S) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ a ∈ c.support ∧ b ∈ c.support ∧
      ∀ x ∈ c.support, x ∈ S := by
  by_cases hadj : G.Adj a b
  · have hrem : (S.erase a |>.erase b).Nonempty := by
      apply Finset.card_pos.1
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, hb⟩),
        Finset.card_erase_of_mem ha]; have := hS.1; omega
    rcases hrem with ⟨c, hc⟩
    have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
    have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hc)).1
    have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
    obtain ⟨p, hp, hcp, hpS⟩ := path_through_vertex_of_two_connected_set hS ha hb hcS hab hca.symm hcb.symm
    have hplen : 2 ≤ p.length := by
      by_contra hlt
      have h1 : p.length = 0 ∨ p.length = 1 := by omega
      rcases h1 with h0 | h1'
      · exact hab (Walk.eq_of_length_eq_zero h0)
      · cases p with
        | nil => simp at h1'
        | cons _ q =>
          cases q with
          | nil =>
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hcp
            rcases hcp with rfl | rfl
            · exact hca rfl
            · exact hcb rfl
          | cons _ _ => simp at h1'
    have hcyc : (p.append (.cons hadj.symm .nil)).IsCycle :=
      isCycle_append_of_inter hp (by rw [Walk.isPath_def]; simp [hab.symm]) hab (by simp; omega)
        (fun x _ hx2 => by simp at hx2; exact hx2.symm)
    refine ⟨a, p.append (.cons hadj.symm .nil), hcyc,
      (mem_support_append_iff _ _ a).2 (Or.inl (Walk.start_mem_support p)),
      (mem_support_append_iff _ _ b).2 (Or.inl (Walk.end_mem_support p)),
      fun x hx => by
        rcases (mem_support_append_iff _ _ x).1 hx with h1 | h2
        · exact hpS x h1
        · simp at h2; rcases h2 with rfl | rfl <;> assumption⟩
  · -- `¬ G.Adj a b`: pick 2 distinct neighbors `n₁, n₂ ∈ S` of `b` and run `menger_two_paths_to_set`!
    obtain ⟨n₁, hn₁S, n₂, hn₂S, hn12, hbn₁, hbn₂⟩ := exists_two_neighbors_in_two_connected_set hS hb
    let T : Finset V := {n₁, n₂}
    have hTS : T ⊆ S := by intro x hx; simp [T] at hx; rcases hx with rfl | rfl <;> assumption
    have haT : a ∉ T := by
      simp [T]
      exact ⟨fun h => hadj (h ▸ hbn₁.symm), fun h => hadj (h ▸ hbn₂.symm)⟩
    have hT2 : 2 ≤ T.card := by simp [T, hn12]
    obtain ⟨t₁, ht₁, t₂, ht₂, ht12, p₁, p₂, hp₁, hp₂, hp₁S, hp₂S, hp₁T, hp₂T, h12⟩ :=
      menger_two_paths_to_set hS ha hTS haT hT2
    have hbt₁ : G.Adj b t₁ := by simp [T] at ht₁; rcases ht₁ with rfl | rfl <;> assumption
    have hbt₂ : G.Adj b t₂ := by simp [T] at ht₂; rcases ht₂ with rfl | rfl <;> assumption
    by_cases hb1 : b ∈ p₁.support
    · let q₁ : G.Walk a b := p₁.takeUntil b hb1
      let q₂ : G.Walk b a := (p₂.concat hbt₂.symm).reverse
      have hb_np2 : b ∉ p₂.support := fun hb2 => by
        have := h12 b hb1 hb2; exact hab this.symm
      have hq₂ : q₂.IsPath := by
        rw [Walk.isPath_def, Walk.support_reverse, List.nodup_reverse, Walk.support_concat,
          List.nodup_append]
        exact ⟨hp₂.support_nodup, List.nodup_singleton b, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst y; exact fun h => hb_np2 (h ▸ hx)⟩
      have hq1_len : 2 ≤ q₁.length := by
        have haux : ∀ (w : G.Walk a b), w.length < 2 → G.Adj a b ∨ a = b := by
          intro w hw
          cases w with
          | nil => exact Or.inr rfl
          | cons h r =>
            cases r with
            | nil => exact Or.inl h
            | cons _ _ => simp at hw
        by_contra hlt
        rcases haux q₁ (by omega) with h | h
        · exact hadj h
        · exact hab h
      have hcyc : (q₁.append q₂).IsCycle := by
        have hq2_len : 1 ≤ q₂.length := by simp [q₂]
        refine isCycle_append_of_inter (hp₁.takeUntil hb1) hq₂ hab (by omega) ?_
        intro x hx1 hx2
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_concat,
          List.mem_append, List.mem_singleton] at hx2
        rcases hx2 with hx2' | rfl
        · exact Or.inl (h12 x (Walk.support_takeUntil_subset_support p₁ hb1 hx1) hx2')
        · exact Or.inr rfl
      refine ⟨a, q₁.append q₂, hcyc,
        (mem_support_append_iff _ _ a).2 (Or.inl (Walk.start_mem_support q₁)),
        (mem_support_append_iff _ _ b).2 (Or.inl (Walk.end_mem_support q₁)),
        fun x hx => by
          rcases (mem_support_append_iff _ _ x).1 hx with h1 | h2
          · exact hp₁S x (Walk.support_takeUntil_subset_support p₁ hb1 h1)
          · rw [Walk.support_reverse, List.mem_reverse, Walk.support_concat,
              List.mem_append, List.mem_singleton] at h2
            rcases h2 with h2' | rfl; exact hp₂S x h2'; exact hb⟩
    · by_cases hb2 : b ∈ p₂.support
      · let q₁ : G.Walk a b := p₂.takeUntil b hb2
        let q₂ : G.Walk b a := (p₁.concat hbt₁.symm).reverse
        have hq₂ : q₂.IsPath := by
          rw [Walk.isPath_def, Walk.support_reverse, List.nodup_reverse, Walk.support_concat,
            List.nodup_append]
          exact ⟨hp₁.support_nodup, List.nodup_singleton b, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst y; exact fun h => hb1 (h ▸ hx)⟩
        have hq2_len : 1 ≤ q₂.length := by simp [q₂]
        have hq1_len : 2 ≤ q₁.length := by
          have haux : ∀ (w : G.Walk a b), w.length < 2 → G.Adj a b ∨ a = b := by
            intro w hw
            cases w with
            | nil => exact Or.inr rfl
            | cons h r =>
              cases r with
              | nil => exact Or.inl h
              | cons _ _ => simp at hw
          by_contra hlt
          rcases haux q₁ (by omega) with h | h
          · exact hadj h
          · exact hab h
        have hcyc : (q₁.append q₂).IsCycle := by
          refine isCycle_append_of_inter (hp₂.takeUntil hb2) hq₂ hab (by omega) ?_
          intro x hx1 hx2
          rw [Walk.support_reverse, List.mem_reverse, Walk.support_concat,
            List.mem_append, List.mem_singleton] at hx2
          rcases hx2 with hx2' | rfl
          · exact Or.inl (h12 x hx2' (Walk.support_takeUntil_subset_support p₂ hb2 hx1))
          · exact Or.inr rfl
        refine ⟨a, q₁.append q₂, hcyc,
          (mem_support_append_iff _ _ a).2 (Or.inl (Walk.start_mem_support q₁)),
          (mem_support_append_iff _ _ b).2 (Or.inl (Walk.end_mem_support q₁)),
          fun x hx => by
            rcases (mem_support_append_iff _ _ x).1 hx with h1 | h2
            · exact hp₂S x (Walk.support_takeUntil_subset_support p₂ hb2 h1)
            · rw [Walk.support_reverse, List.mem_reverse, Walk.support_concat,
                List.mem_append, List.mem_singleton] at h2
              rcases h2 with h2' | rfl; exact hp₁S x h2'; exact hb⟩
      · -- Neither `p₁` nor `p₂` visits `b`: join `p₁ ++ [t₁, b]` and `[b, t₂] ++ p₂.reverse`!
        let q₁ : G.Walk a b := p₁.concat hbt₁.symm
        let q₂ : G.Walk b a := .cons hbt₂ p₂.reverse
        have hq₁ : q₁.IsPath := by
          rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
          exact ⟨hp₁.support_nodup, List.nodup_singleton b, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst y; exact fun h => hb1 (h ▸ hx)⟩
        have hq₂ : q₂.IsPath := by
          rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
          exact ⟨by rw [Walk.support_reverse, List.mem_reverse]; exact hb2,
            by rw [Walk.support_reverse]; exact List.nodup_reverse.2 hp₂.support_nodup⟩
        have hp1_len : 1 ≤ p₁.length := by
          by_contra h0
          have hat : a = t₁ := @Walk.eq_of_length_eq_zero _ _ _ _ p₁ (by omega)
          exact haT (hat ▸ ht₁)
        have hcyc : (q₁.append q₂).IsCycle := by
          refine isCycle_append_of_inter hq₁ hq₂ hab (by simp [q₁, q₂]; omega) ?_
          intro x hx1 hx2
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx1
          rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at hx2
          rcases hx1 with hx1' | hx1b <;> rcases hx2 with hx2b | hx2'
          · exact (hb1 (hx2b ▸ hx1')).elim
          · exact Or.inl (h12 x hx1' hx2')
          · exact Or.inr hx1b
          · exact (hb2 (hx1b ▸ hx2')).elim
        refine ⟨a, q₁.append q₂, hcyc,
          (mem_support_append_iff _ _ a).2 (Or.inl (by simp [q₁])),
          (mem_support_append_iff _ _ b).2 (Or.inr (by simp [q₂])),
          fun x hx => by
            rcases (mem_support_append_iff _ _ x).1 hx with h1 | h2
            · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at h1
              rcases h1 with h1' | rfl; exact hp₁S x h1'; exact hb
            · rw [Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse] at h2
              rcases h2 with rfl | h2'; exact hb; exact hp₂S x h2'⟩

/-- Every cycle induces a 2-connected vertex set. -/
lemma cycle_isTwoConnectedSet [DecidableEq V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : IsTwoConnectedSet G c.support.toFinset := by
  have hcard : 3 ≤ c.support.toFinset.card := by
    have hnod : c.support.tail.Nodup := hc.support_nodup
    have heq : c.support.toFinset = c.support.tail.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      cases h : c with
      | nil => exact (hc.ne_nil h).elim
      | cons _ rest =>
        simp only [Walk.support_cons, List.mem_cons, List.tail_cons]
        exact ⟨fun hx => hx.elim (fun hxu => hxu ▸ Walk.end_mem_support rest) id, Or.inr⟩
    rw [heq, List.toFinset_card_of_nodup hnod]
    have hlen := hc.three_le_length
    have : c.support.tail.length = c.length := by simp
    omega
  refine ⟨hcard, fun z hz => ?_⟩
  have hzc : z ∈ c.support := List.mem_toFinset.1 hz
  obtain ⟨x, y, p, _, _, _, _, hz_np, _, hsup, _⟩ := cycle_split_at_vertex hc hzc
  have hp_in : ∀ w ∈ p.support, w ∈ (c.support.toFinset.erase z : Finset V) := fun w hw =>
    Finset.mem_erase.2 ⟨fun heq => hz_np (heq ▸ hw), List.mem_toFinset.2 ((hsup w).2 (Or.inr hw))⟩
  have hne : ((c.support.toFinset.erase z : Finset V) : Set V).Nonempty :=
    ⟨x, hp_in x (Walk.start_mem_support p)⟩
  refine ⟨hne, fun a ha b hb => ?_⟩
  have ha_p : a ∈ p.support := by
    have := (hsup a).1 (List.mem_toFinset.1 (Finset.mem_of_mem_erase ha))
    exact this.resolve_left (Finset.mem_erase.1 ha).1
  have hb_p : b ∈ p.support := by
    have := (hsup b).1 (List.mem_toFinset.1 (Finset.mem_of_mem_erase hb))
    exact this.resolve_left (Finset.mem_erase.1 hb).1
  exact (HasPathIn.of_walk (p.dropUntil a ha_p) (fun w hw =>
      hp_in w (Walk.support_dropUntil_subset_support p ha_p hw))).trans
    (HasPathIn.of_walk (p.dropUntil b hb_p) (fun w hw =>
      hp_in w (Walk.support_dropUntil_subset_support p hb_p hw))).symm

/-- Adding an ear (a simple path `p : G.Walk u w` with distinct endpoints `u, w ∈ S` whose internal
vertices avoid `S`) preserves 2-connectivity of `S`. -/
lemma ear_preserves_isTwoConnectedSet [DecidableEq V] {G : SimpleGraph V} {S : Finset V}
    {u w : V} (hS : IsTwoConnectedSet G S) (hu : u ∈ S) (hw : w ∈ S) (_huw : u ≠ w)
    (p : G.Walk u w) (hp : p.IsPath)
    (_hinter : ∀ x ∈ p.support, x ∈ S → x = u ∨ x = w) :
    IsTwoConnectedSet G (S ∪ p.support.toFinset) := by
  let S' : Finset V := S ∪ p.support.toFinset
  have hcard : 3 ≤ S'.card := le_trans hS.1 (Finset.card_le_card Finset.subset_union_left)
  refine ⟨hcard, fun z hz => ?_⟩
  have hne : ((S'.erase z : Finset V) : Set V).Nonempty := by
    apply Finset.coe_nonempty.2
    apply Finset.card_pos.1
    rw [Finset.card_erase_of_mem hz]
    exact Nat.sub_pos_of_lt (lt_of_lt_of_le (by norm_num) hcard)
  -- Helper: every `x ∈ p.support \ {z}` connects inside `S'.erase z` to either `u` or `w` (avoiding `z`)
  have toEnd : ∀ x ∈ p.support, x ≠ z →
      (u ≠ z ∧ HasPathIn G ((S'.erase z : Finset V) : Set V) x u) ∨
      (w ≠ z ∧ HasPathIn G ((S'.erase z : Finset V) : Set V) x w) := by
    intro x hxp hxz
    by_cases hz_pre : z ∈ (p.takeUntil x hxp).support
    · right
      have hz_nsuf : z ∉ (p.dropUntil x hxp).support := by
        intro hz_s
        have hnd := hp.support_nodup
        rw [← Walk.take_spec p hxp, Walk.support_append, List.nodup_append] at hnd
        have htail : z ∈ (p.dropUntil x hxp).support.tail := by
          cases hc : p.dropUntil x hxp with
          | nil => simp [hc] at hz_s; exact (hxz hz_s.symm).elim
          | cons _ _ =>
            rw [hc, Walk.support_cons, List.mem_cons] at hz_s
            rcases hz_s with h1 | h2; exact (hxz h1.symm).elim; simpa [hc] using h2
        exact hnd.2.2 z hz_pre z htail rfl
      refine ⟨fun hwz => hz_nsuf (hwz ▸ Walk.end_mem_support _), ?_⟩
      exact HasPathIn.of_walk (p.dropUntil x hxp) (fun y hy =>
        Finset.mem_erase.2 ⟨fun hyz => hz_nsuf (hyz ▸ hy),
          Finset.mem_union_right S (List.mem_toFinset.2 (Walk.support_dropUntil_subset_support p hxp hy))⟩)
    · left
      refine ⟨fun huz => hz_pre (huz ▸ Walk.start_mem_support _), ?_⟩
      exact (HasPathIn.of_walk (p.takeUntil x hxp) (fun y hy =>
        show y ∈ S'.erase z from Finset.mem_erase.2 ⟨fun hyz => hz_pre (hyz ▸ hy),
          Finset.mem_union_right S (List.mem_toFinset.2 (Walk.support_takeUntil_subset_support p hxp hy))⟩)).symm
  by_cases hzS : z ∈ S
  · -- Deleting `z ∈ S`: `S.erase z` stays connected, and every vertex of `p` reaches `u` or `w` in `S.erase z`
    have hconnS : ∀ a ∈ S.erase z, ∀ b ∈ S.erase z,
        HasPathIn G ((S'.erase z : Finset V) : Set V) a b := fun a ha b hb =>
      ((hS.2 z hzS).2 a ha b hb).mono (fun y hy =>
        Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hy).1,
          Finset.mem_union_left _ (Finset.mem_of_mem_erase hy)⟩)
    have hconnToS : ∀ a ∈ S'.erase z, ∃ a₀ ∈ S.erase z,
        HasPathIn G ((S'.erase z : Finset V) : Set V) a a₀ := fun a ha => by
      have ha_nz : a ≠ z := (Finset.mem_erase.1 ha).1
      rcases Finset.mem_union.1 (Finset.mem_of_mem_erase ha) with haS | hap
      · exact ⟨a, Finset.mem_erase.2 ⟨ha_nz, haS⟩,
          HasPathIn.refl (Finset.mem_erase.2 ⟨ha_nz, Finset.mem_union_left _ haS⟩)⟩
      · rcases toEnd a (List.mem_toFinset.1 hap) ha_nz with ⟨huz, hp'⟩ | ⟨hwz, hp'⟩
        · exact ⟨u, Finset.mem_erase.2 ⟨huz, hu⟩, hp'⟩
        · exact ⟨w, Finset.mem_erase.2 ⟨hwz, hw⟩, hp'⟩
    refine ⟨hne, fun a ha b hb => ?_⟩
    obtain ⟨a₀, ha₀, hpa⟩ := hconnToS a ha
    obtain ⟨b₀, hb₀, hpb⟩ := hconnToS b hb
    exact hpa.trans ((hconnS a₀ ha₀ b₀ hb₀).trans hpb.symm)
  · -- Deleting `z ∉ S`: `S` stays connected (so `u` and `w` stay connected inside `S`!)
    have hconnS : ∀ a ∈ S, ∀ b ∈ S,
        HasPathIn G ((S'.erase z : Finset V) : Set V) a b := fun a ha b hb => by
      have hconn_all : HasPathIn G (S : Set V) a b := by
        obtain ⟨c, hc⟩ : ((S.erase a).erase b).Nonempty := by
          apply Finset.card_pos.1
          have h1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
          by_cases hab : a = b
          · subst hab; rw [Finset.erase_idem]; have := hS.1; omega
          · have := Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hab, hb⟩)
            have := hS.1; omega
        have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
        have hca_mem : c ∈ S.erase a := Finset.mem_of_mem_erase hc
        have hca : c ≠ a := (Finset.mem_erase.1 hca_mem).1
        have hcS : c ∈ S := Finset.mem_of_mem_erase hca_mem
        exact ((hS.2 c hcS).2 a (Finset.mem_erase.2 ⟨hca.symm, ha⟩)
          b (Finset.mem_erase.2 ⟨hcb.symm, hb⟩)).mono (fun y hy => Finset.mem_of_mem_erase hy)
      exact hconn_all.mono (fun y hy =>
        show y ∈ S'.erase z from Finset.mem_erase.2 ⟨fun hyz => hzS (hyz ▸ hy), Finset.mem_union_left _ hy⟩)
    have hconnToS : ∀ a ∈ S'.erase z, ∃ a₀ ∈ S,
        HasPathIn G ((S'.erase z : Finset V) : Set V) a a₀ := fun a ha => by
      have ha_nz : a ≠ z := (Finset.mem_erase.1 ha).1
      rcases Finset.mem_union.1 (Finset.mem_of_mem_erase ha) with haS | hap
      · exact ⟨a, haS, HasPathIn.refl (Finset.mem_erase.2 ⟨ha_nz, Finset.mem_union_left _ haS⟩)⟩
      · rcases toEnd a (List.mem_toFinset.1 hap) ha_nz with ⟨_, hp'⟩ | ⟨_, hp'⟩
        · exact ⟨u, hu, hp'⟩
        · exact ⟨w, hw, hp'⟩
    refine ⟨hne, fun a ha b hb => ?_⟩
    obtain ⟨a₀, ha₀, hpa⟩ := hconnToS a ha
    obtain ⟨b₀, hb₀, hpb⟩ := hconnToS b hb
    exact hpa.trans ((hconnS a₀ ha₀ b₀ hb₀).trans hpb.symm)

/-- Along any simple path `p`, two vertices `x₁, x₂ ∈ p.support` are linearly ordered: either
`p` decomposes as `u → x₁ → x₂ → a` or as `u → x₂ → x₁ → a` with pairwise-meeting-only-at-endpoints
subpaths. -/
lemma isPath_split_two [DecidableEq V] {G : SimpleGraph V} {u a x₁ x₂ : V}
    {p : G.Walk u a} (hp : p.IsPath) (hx₁ : x₁ ∈ p.support) (hx₂ : x₂ ∈ p.support) :
    (∃ (p₁ : G.Walk u x₁) (p₂ : G.Walk x₁ x₂) (p₃ : G.Walk x₂ a),
      p₁.IsPath ∧ p₂.IsPath ∧ p₃.IsPath ∧
      (∀ z ∈ p₁.support, z ∈ p.support) ∧
      (∀ z ∈ p₂.support, z ∈ p.support) ∧
      (∀ z ∈ p₃.support, z ∈ p.support) ∧
      (∀ z ∈ p₁.support, z ∈ p₃.support → x₁ = x₂ ∧ z = x₁)) ∨
    (∃ (p₁ : G.Walk u x₂) (p₂ : G.Walk x₂ x₁) (p₃ : G.Walk x₁ a),
      p₁.IsPath ∧ p₂.IsPath ∧ p₃.IsPath ∧
      (∀ z ∈ p₁.support, z ∈ p.support) ∧
      (∀ z ∈ p₂.support, z ∈ p.support) ∧
      (∀ z ∈ p₃.support, z ∈ p.support) ∧
      (∀ z ∈ p₁.support, z ∈ p₃.support → x₂ = x₁ ∧ z = x₂)) := by
  have hspec1 : (p.takeUntil x₁ hx₁).append (p.dropUntil x₁ hx₁) = p := Walk.take_spec p hx₁
  have hx2_in : x₂ ∈ (p.takeUntil x₁ hx₁).support ∨ x₂ ∈ (p.dropUntil x₁ hx₁).support :=
    (mem_support_append_iff _ _ x₂).1 (hspec1.symm ▸ hx₂)
  rcases hx2_in with h_pre | h_suf
  · right
    let q₁ := (p.takeUntil x₁ hx₁).takeUntil x₂ h_pre
    let q₂ := (p.takeUntil x₁ hx₁).dropUntil x₂ h_pre
    let q₃ := p.dropUntil x₁ hx₁
    have hnd1 : ((p.takeUntil x₁ hx₁).support ++ q₃.support.tail).Nodup := by
      rw [← Walk.support_append, hspec1]; exact hp.support_nodup
    have hnd2 : (q₁.support ++ q₂.support.tail).Nodup := by
      rw [← Walk.support_append, Walk.take_spec _ h_pre]; exact (hp.takeUntil hx₁).support_nodup
    refine ⟨q₁, q₂, q₃, (hp.takeUntil hx₁).takeUntil h_pre, (hp.takeUntil hx₁).dropUntil h_pre,
      hp.dropUntil hx₁,
      fun z hz => Walk.support_takeUntil_subset_support p hx₁ (Walk.support_takeUntil_subset_support _ h_pre hz),
      fun z hz => Walk.support_takeUntil_subset_support p hx₁ (Walk.support_dropUntil_subset_support _ h_pre hz),
      fun z hz => Walk.support_dropUntil_subset_support p hx₁ hz,
      fun z hz1 hz3 => ?_⟩
    have hz_t1 : z ∈ (p.takeUntil x₁ hx₁).support := Walk.support_takeUntil_subset_support _ h_pre hz1
    have hz_eq1 : z = x₁ := by
      by_contra hne
      have htail : z ∈ q₃.support.tail := by
        cases hc : q₃ with
        | nil => simp [hc] at hz3; exact (hne hz3).elim
        | cons _ _ =>
          rw [hc, Walk.support_cons, List.mem_cons] at hz3
          rcases hz3 with h | h; exact (hne h).elim; simpa [hc] using h
      exact (List.nodup_append.1 hnd1).2.2 z hz_t1 z htail rfl
    subst z
    have hz_eq2 : x₁ = x₂ := by
      by_contra hne
      have htail : x₁ ∈ q₂.support.tail := by
        cases hc : q₂ with
        | nil => exact (hne rfl).elim
        | cons _ _ =>
          have hmem : x₁ ∈ q₂.support := Walk.end_mem_support q₂
          rw [hc, Walk.support_cons, List.mem_cons] at hmem
          rcases hmem with h | h; exact (hne h).elim; simp [h]
      exact (List.nodup_append.1 hnd2).2.2 x₁ hz1 x₁ htail rfl
    exact ⟨hz_eq2.symm, hz_eq2⟩
  · left
    let q₁ := p.takeUntil x₁ hx₁
    let q₂ := (p.dropUntil x₁ hx₁).takeUntil x₂ h_suf
    let q₃ := (p.dropUntil x₁ hx₁).dropUntil x₂ h_suf
    have hnd1 : (q₁.support ++ (p.dropUntil x₁ hx₁).support.tail).Nodup := by
      rw [← Walk.support_append, hspec1]; exact hp.support_nodup
    have hnd2 : (q₂.support ++ q₃.support.tail).Nodup := by
      rw [← Walk.support_append, Walk.take_spec _ h_suf]; exact (hp.dropUntil hx₁).support_nodup
    refine ⟨q₁, q₂, q₃, hp.takeUntil hx₁, (hp.dropUntil hx₁).takeUntil h_suf,
      (hp.dropUntil hx₁).dropUntil h_suf,
      fun z hz => Walk.support_takeUntil_subset_support p hx₁ hz,
      fun z hz => Walk.support_dropUntil_subset_support p hx₁ (Walk.support_takeUntil_subset_support _ h_suf hz),
      fun z hz => Walk.support_dropUntil_subset_support p hx₁ (Walk.support_dropUntil_subset_support _ h_suf hz),
      fun z hz1 hz3 => ?_⟩
    have hz_d1 : z ∈ (p.dropUntil x₁ hx₁).support := Walk.support_dropUntil_subset_support _ h_suf hz3
    have hz_eq1 : z = x₁ := by
      by_contra hne
      have htail : z ∈ (p.dropUntil x₁ hx₁).support.tail := by
        cases hc : p.dropUntil x₁ hx₁ with
        | nil => simp [hc] at hz_d1; exact (hne hz_d1).elim
        | cons _ _ =>
          rw [hc, Walk.support_cons, List.mem_cons] at hz_d1
          rcases hz_d1 with h | h; exact (hne h).elim; simpa [hc] using h
      exact (List.nodup_append.1 hnd1).2.2 z hz1 z htail rfl
    subst z
    have hz_eq2 : x₁ = x₂ := by
      by_contra hne
      have htail : x₁ ∈ q₃.support.tail := by
        cases hc : q₃ with
        | nil => simp [hc] at hz3; exact (hne hz3).elim
        | cons _ _ =>
          rw [hc, Walk.support_cons, List.mem_cons] at hz3
          rcases hz3 with h | h; exact (hne h).elim; simpa [hc] using h
      exact (List.nodup_append.1 hnd2).2.2 x₁ (Walk.start_mem_support q₂) x₁ htail rfl
    exact ⟨hz_eq2, rfl⟩

/-- Block-Path Lemma: in a 3-connected graph `G`, if `K` is a component-like subset attaching to
`u, w` and via `a ∈ K` to `z` (with `u, w, z` pairwise distinct and outside `K`), and
`insert u K` is connected, then there exists a neighbor `s ∈ K` of `w` and a simple path from `u`
to `a` in `insert u K` passing through `s`. -/
lemma block_path_hitting_neighbor [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h3 : IsThreeConnected G) {K : Finset V} {u w a z : V}
    (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z)
    (huK : u ∉ K) (hwK : w ∉ K) (hzK : z ∉ K) (haK : a ∈ K)
    (hbound : ∀ y ∈ K, ∀ t : V, G.Adj y t → t ∈ K ∨ t = u ∨ t = w ∨ (y = a ∧ t = z))
    (hconn : IsConnectedSet G ((insert u K : Finset V) : Set V)) :
    ∃ s ∈ K, G.Adj w s ∧ ∃ p : G.Walk u a, p.IsPath ∧ s ∈ p.support ∧
      ∀ y ∈ p.support, y = u ∨ y ∈ K := by
  obtain ⟨s, hsK, hws⟩ : ∃ s ∈ K, G.Adj w s := by
    have hpath := (h3.2 u z).2 a (by simp [show a ≠ u from fun h => huK (h ▸ haK),
      show a ≠ z from fun h => hzK (h ▸ haK)]) w (by simp [huw.symm, hwz])
    rcases hpath with ⟨pw, _, hpwS⟩
    obtain ⟨t, ht, q, _, hqsub, hqfirst⟩ := first_hit_in_set pw (Kᶜ : Set V) hwK
    have ht_nK : t ∉ K := ht
    cases hrev : q.reverse with
    | nil =>
      exact (ht_nK haK).elim
    | @cons _ s _ hts _ =>
      have hs_q : s ∈ q.support := by
        rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
      have hsK' : s ∈ K := by
        by_contra hns
        exact G.ne_of_adj hts (hqfirst s hs_q hns).symm
      have ht_nu : t ≠ u := fun h => hpwS t (hqsub t (Walk.end_mem_support q)) (by simp [h])
      have ht_nz : t ≠ z := fun h => hpwS t (hqsub t (Walk.end_mem_support q)) (by simp [h])
      rcases hbound s hsK' t hts.symm with h | h | h | ⟨_, h⟩
      · exact (ht_nK h).elim
      · exact (ht_nu h).elim
      · exact ⟨s, hsK', h ▸ hts⟩
      · exact (ht_nz h).elim
  obtain ⟨p, hp, hpS⟩ := hconn.2 u (by simp) a (by simp [haK])
  by_cases hsp : s ∈ p.support
  · exact ⟨s, hsK, hws, p, hp, hsp, fun y hy => by simpa using hpS y hy⟩
  let S : Finset V := insert u K
  let T : Finset V := p.support.toFinset
  have hTS : T ⊆ S := fun y hy => hpS y (List.mem_toFinset.1 hy)
  have hsT : s ∉ T := fun hm => hsp (List.mem_toFinset.1 hm)
  have hT2 : 2 ≤ T.card := by
    have hua : u ≠ a := fun h => huK (h ▸ haK)
    exact Finset.one_lt_card.2 ⟨u, List.mem_toFinset.2 (Walk.start_mem_support p),
      a, List.mem_toFinset.2 (Walk.end_mem_support p), hua⟩
  -- Key observation: any walk from `s ∈ K \ T` avoiding `w` hits `T` BEFORE leaving `K`!
  have hreach : ∀ q ∈ S, q ≠ s →
      ∃ t ∈ T, t ≠ q ∧ HasPathIn G ((S.erase q : Finset V) : Set V) s t := by
    intro q _ hqs
    have ⟨t_tgt, ht_tgt, ht_nq, ht_nw⟩ : ∃ t_tgt, (t_tgt = u ∨ t_tgt = a) ∧ t_tgt ≠ q ∧ t_tgt ≠ w := by
      by_cases hqa : q = a
      · exact ⟨u, Or.inl rfl, hqa ▸ (fun h => huK (h ▸ haK)), huw⟩
      · exact ⟨a, Or.inr rfl, Ne.symm hqa, fun h => hwK (h ▸ haK)⟩
    have hs_nw : s ≠ w := fun h => hwK (h ▸ hsK)
    have ⟨pw, _, hpw⟩ := (h3.2 w q).2 s (by simp [hs_nw, hqs.symm])
      t_tgt (by simp [ht_nw, ht_nq])
    have ht_tgt_T : t_tgt ∈ T := by
      rcases ht_tgt with rfl | rfl
      · exact List.mem_toFinset.2 (Walk.start_mem_support p)
      · exact List.mem_toFinset.2 (Walk.end_mem_support p)
    -- Stop at FIRST hit in `Kᶜ ∪ T`!
    obtain ⟨t, htU, r, _, hrsub, hrfirst⟩ :=
      first_hit_in_set pw ({x | x ∉ K ∨ x ∈ T} : Set V) (Or.inr ht_tgt_T)
    have ht_in_T : t ∈ T := by
      rcases htU with ht_nK | htT
      · cases hrev : r.reverse with
        | nil =>
          exact (ht_nK hsK).elim
        | @cons _ l _ htl _ =>
          have hl_r : l ∈ r.support := by
            rw [← List.mem_reverse, ← Walk.support_reverse, hrev]; simp
          have hlK : l ∈ K := by
            by_contra hnl
            exact G.ne_of_adj htl (hrfirst l hl_r (Or.inl hnl)).symm
          have ht_nw' : t ≠ w := fun h => hpw t (hrsub t (Walk.end_mem_support r)) (by simp [h])
          rcases hbound l hlK t htl.symm with h | h | h | ⟨rfl, _⟩
          · exact (ht_nK h).elim
          · exact h ▸ List.mem_toFinset.2 (Walk.start_mem_support p)
          · exact (ht_nw' h).elim
          · have : l = t := hrfirst l hl_r (Or.inr (List.mem_toFinset.2 (Walk.end_mem_support p)))
            exact (G.ne_of_adj htl this.symm).elim
      · exact htT
    have hr_in : ∀ x ∈ r.support, x ∈ S ∧ x ≠ q := by
      intro x hx
      refine ⟨?_, fun h => hpw x (hrsub x hx) (by simp [h])⟩
      by_cases hxK : x ∈ K
      · exact Finset.mem_insert_of_mem hxK
      · have hxt : x = t := hrfirst x hx (Or.inl hxK)
        exact hTS (hxt ▸ ht_in_T)
    exact ⟨t, ht_in_T, (hr_in t (Walk.end_mem_support r)).2,
      HasPathIn.of_walk r (fun x hx => Finset.mem_erase.2 ⟨(hr_in x hx).2, (hr_in x hx).1⟩)⟩
  obtain ⟨t₁, ht₁, t₂, ht₂, ht12, r₁, r₂, hr₁, hr₂, hr₁S, hr₂S, hr₁T, hr₂T, hr12⟩ :=
    menger_two_paths_to_set_local (Finset.mem_insert_of_mem hsK) hTS hsT hT2 hreach
  have ht₁p : t₁ ∈ p.support := List.mem_toFinset.1 ht₁
  have ht₂p : t₂ ∈ p.support := List.mem_toFinset.1 ht₂
  have splice : ∀ {x₁ x₂ : V} (q₁ : G.Walk s x₁) (q₂ : G.Walk s x₂)
      (p₁ : G.Walk u x₁) (p₂ : G.Walk x₁ x₂) (p₃ : G.Walk x₂ a),
      x₁ ≠ x₂ → p₁.IsPath → p₃.IsPath → q₁.IsPath → q₂.IsPath →
      (∀ z ∈ p₁.support, z ∈ p.support) → (∀ z ∈ p₃.support, z ∈ p.support) →
      (∀ z ∈ p₁.support, z ∈ p₃.support → x₁ = x₂ ∧ z = x₁) →
      (∀ z ∈ q₁.support, z ∈ S) → (∀ z ∈ q₂.support, z ∈ S) →
      (∀ z ∈ q₁.support, z ∈ p.support → z = x₁) →
      (∀ z ∈ q₂.support, z ∈ p.support → z = x₂) →
      (∀ z ∈ q₁.support, z ∈ q₂.support → z = s) →
      ∃ p' : G.Walk u a, p'.IsPath ∧ s ∈ p'.support ∧ ∀ y ∈ p'.support, y = u ∨ y ∈ K := by
    intro x₁ x₂ q₁ q₂ p₁ _ p₃ hne hp₁ hp₃ hq₁ hq₂ hp₁P hp₃P hp13 hq₁S hq₂S hq₁P hq₂P hq12
    let mid : G.Walk x₁ x₂ := q₁.reverse.append q₂
    have hmid : mid.IsPath := isPath_append_of_inter hq₁.reverse hq₂ (fun z hz1 hz2 =>
      hq12 z (by simpa [Walk.support_reverse] using hz1) hz2)
    have h1m : (p₁.append mid).IsPath := isPath_append_of_inter hp₁ hmid (fun z hz1 hz2 => by
      rcases (mem_support_append_iff _ _ z).1 hz2 with h1 | h2
      · exact hq₁P z (by simpa [Walk.support_reverse] using h1) (hp₁P z hz1)
      · have hzx2 := hq₂P z h2 (hp₁P z hz1); subst z
        exact (hne (hp13 x₂ hz1 (Walk.start_mem_support p₃)).1).elim)
    have hall : ((p₁.append mid).append p₃).IsPath := isPath_append_of_inter h1m hp₃ (fun z hz1 hz3 => by
      rcases (mem_support_append_iff _ _ z).1 hz1 with h1 | hm
      · exact (hne (hp13 z h1 hz3).1).elim
      · rcases (mem_support_append_iff _ _ z).1 hm with hm1 | hm2
        · have hzx1 := hq₁P z (by simpa [Walk.support_reverse] using hm1) (hp₃P z hz3)
          subst z
          exact (hne (hp13 x₁ (Walk.end_mem_support p₁) hz3).1).elim
        · exact hq₂P z hm2 (hp₃P z hz3))
    refine ⟨(p₁.append mid).append p₃, hall, ?_, ?_⟩
    · exact (mem_support_append_iff _ _ s).2 (Or.inl ((mem_support_append_iff _ _ s).2
        (Or.inr ((mem_support_append_iff _ _ s).2 (Or.inr (Walk.start_mem_support q₂))))))
    · intro y hy
      rcases (mem_support_append_iff _ _ y).1 hy with h1 | h3
      · rcases (mem_support_append_iff _ _ y).1 h1 with hp1 | hm
        · simpa using hpS y (hp₁P y hp1)
        · rcases (mem_support_append_iff _ _ y).1 hm with hm1 | hm2
          · simpa [S] using hq₁S y (by simpa [Walk.support_reverse] using hm1)
          · simpa [S] using hq₂S y hm2
      · simpa using hpS y (hp₃P y h3)
  rcases isPath_split_two hp ht₁p ht₂p with
    ⟨p₁, p₂, p₃, hp₁, _, hp₃, hp₁P, _, hp₃P, hp13⟩ |
    ⟨p₁, p₂, p₃, hp₁, _, hp₃, hp₁P, _, hp₃P, hp13⟩
  · obtain ⟨p', hp', hsp', hp'S⟩ := splice r₁ r₂ p₁ p₂ p₃ ht12 hp₁ hp₃ hr₁ hr₂ hp₁P hp₃P hp13
      hr₁S hr₂S (fun z hz hpz => hr₁T z hz (List.mem_toFinset.2 hpz))
      (fun z hz hpz => hr₂T z hz (List.mem_toFinset.2 hpz)) hr12
    exact ⟨s, hsK, hws, p', hp', hsp', hp'S⟩
  · obtain ⟨p', hp', hsp', hp'S⟩ := splice r₂ r₁ p₁ p₂ p₃ ht12.symm hp₁ hp₃ hr₂ hr₁ hp₁P hp₃P hp13
      hr₂S hr₁S (fun z hz hpz => hr₂T z hz (List.mem_toFinset.2 hpz))
      (fun z hz hpz => hr₁T z hz (List.mem_toFinset.2 hpz)) (fun z hz2 hz1 => hr12 z hz1 hz2)
    exact ⟨s, hsK, hws, p', hp', hsp', hp'S⟩

end Erdos916Proofs
