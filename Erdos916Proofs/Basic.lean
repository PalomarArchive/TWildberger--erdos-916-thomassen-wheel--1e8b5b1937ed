/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Basic Definitions, Edge Counting, and Cycle Surgery for Erdős Problem #916

Core abstractions for the proof of Thomassen's 1974 theorem (`Erdos916.erdos_916`):
* `IsGoodVertex G v` and `goodSet G`: a vertex `v` outside a cycle `c` adjacent to at least 3
  distinct vertices of `c.support`.
* Monotonicity under supergraphs and injective graph homomorphisms.
* Exact edge-counting utilities via `edgesIn G S`, `addEdge`, `addApex`, and induced subgraphs.
* Walk and cycle surgery lemmas: `isPath_append_of_inter`, `isCycle_append_of_inter`,
  `cycle_split_at_vertex`, `cycle_split_at_edge`, `isGoodVertex_replace_edge`, and
  `isGoodVertex_of_add_apex`.
-/

@[expose] public section

open SimpleGraph

namespace Erdos916Proofs

variable {V W : Type*}

/-- A vertex `v` is *good* in `G` if there exists a cycle `c` in `G` avoiding `v` and a set `s` of
three distinct vertices on `c.support` all adjacent to `v`. -/
def IsGoodVertex (G : SimpleGraph V) (v : V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ v ∉ c.support ∧
    ∃ s : Finset V, s.card = 3 ∧ ∀ w ∈ s, w ∈ c.support ∧ G.Adj v w

/-- The finset of all good vertices of a finite graph `G`. -/
noncomputable def goodSet [Fintype V] (G : SimpleGraph V) : Finset V := by
  classical exact Finset.univ.filter (IsGoodVertex G)

lemma mem_goodSet [Fintype V] (G : SimpleGraph V) (v : V) :
    v ∈ goodSet G ↔ IsGoodVertex G v := by
  classical simp [goodSet]

lemma isGoodVertex_of_le {G H : SimpleGraph V} (h : G ≤ H) {v : V} (hv : IsGoodVertex G v) :
    IsGoodVertex H v := by
  rcases hv with ⟨u, c, hc, hnv, s, hs, hsw⟩
  refine ⟨u, c.mapLe h, hc.mapLe h, ?_, s, hs, ?_⟩
  · simpa [Walk.support_map] using hnv
  · intro w hw
    obtain ⟨hm, ha⟩ := hsw w hw
    exact ⟨by simpa [Walk.support_map] using hm, h ha⟩

lemma goodSet_subset_of_le [Fintype V] {G H : SimpleGraph V} (h : G ≤ H) :
    goodSet G ⊆ goodSet H := fun _ hv =>
  (mem_goodSet H _).2 (isGoodVertex_of_le h ((mem_goodSet G _).1 hv))

lemma isGoodVertex_of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {v : V} (hv : IsGoodVertex G v) :
    IsGoodVertex H (f v) := by
  classical
  rcases hv with ⟨u, c, hc, hnv, s, hs, hsw⟩
  refine ⟨f u, c.map f, (Walk.isCycle_map_iff_of_injective hf).2 hc, ?_, s.image f, ?_, ?_⟩
  · simpa [Walk.support_map, hf.eq_iff] using hnv
  · rw [Finset.card_image_of_injective _ hf, hs]
  · intro w hw
    rcases Finset.mem_image.1 hw with ⟨w', hw', rfl⟩
    obtain ⟨hm, ha⟩ := hsw w' hw'
    exact ⟨by simpa [Walk.support_map] using List.mem_map_of_mem hm, f.map_rel ha⟩

lemma isGoodVertex_of_induce {G : SimpleGraph V} {S : Set V} {v : S}
    (hv : IsGoodVertex (G.induce S) v) : IsGoodVertex G v.val :=
  isGoodVertex_of_embedding (Embedding.induce S).toHom Subtype.val_injective hv

lemma isGoodVertex_of_three_subset {G : SimpleGraph V} {u v : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hnv : v ∉ c.support) {a b d : V}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha : a ∈ c.support ∧ G.Adj v a)
    (hb : b ∈ c.support ∧ G.Adj v b)
    (hd : d ∈ c.support ∧ G.Adj v d) : IsGoodVertex G v := by
  classical
  refine ⟨u, c, hc, hnv, {a, b, d}, by simp [hab, had, hbd], ?_⟩
  intro w hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl <;> assumption

/-! ### Walk & Cycle Surgery -/

lemma not_mem_support_tail_of_isPath {G : SimpleGraph V} {u w : V} {p : G.Walk u w}
    (hp : p.IsPath) : u ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ _ =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1

lemma mem_support_append_iff {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (x : V) :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  rw [Walk.support_append, List.mem_append]
  constructor
  · rintro (h | h); exact Or.inl h; exact Or.inr (List.mem_of_mem_tail h)
  · rintro (h | h)
    · exact Or.inl h
    · cases q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at h
        exact Or.inl (h ▸ Walk.end_mem_support p)
      | cons _ _ =>
        rw [Walk.support_cons, List.mem_cons] at h
        rcases h with rfl | ht
        · exact Or.inl (Walk.end_mem_support p)
        · exact Or.inr (by simpa using ht)

lemma isPath_append_of_inter {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = v) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro x hxp y hyq hxy
  subst hxy
  have hxv : x = v := hinter x hxp (List.mem_of_mem_tail hyq)
  exact not_mem_support_tail_of_isPath hq (hxv ▸ hyq)

lemma isCycle_append_of_inter {G : SimpleGraph V} {u w : V}
    {p : G.Walk u w} {q : G.Walk w u}
    (hp : p.IsPath) (hq : q.IsPath)
    (hne : u ≠ w) (hlen : 3 ≤ p.length + q.length)
    (hinter : ∀ x ∈ p.support, x ∈ q.support → x = u ∨ x = w) :
    (p.append q).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨?_, by rw [Walk.length_append]; exact hlen⟩
  cases p with
  | nil => exact (hne rfl).elim
  | cons h p' =>
    have hp'_nd : p'.support.Nodup := (List.nodup_cons.1 hp.support_nodup).2
    have hu_np' : u ∉ p'.support := (List.nodup_cons.1 hp.support_nodup).1
    have hpath_app : (p'.append q).IsPath :=
      isPath_append_of_inter ((Walk.isPath_def _).2 hp'_nd) hq (fun x hxp' hxq => by
        rcases hinter x (List.mem_cons_of_mem u hxp') hxq with rfl | rfl
        · exact (hu_np' hxp').elim
        · rfl)
    rw [Walk.isPath_def]
    have hsup_tail : (Walk.cons h p' |>.append q).tail.support = (p'.append q).support := by
      simp [Walk.cons_append, Walk.tail_cons, Walk.support_copy]
    rw [hsup_tail]
    exact hpath_app.support_nodup

lemma isGoodVertex_of_triangle {G : SimpleGraph V} {v a b c : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : IsGoodVertex G v := by
  have hp : (Walk.cons hab Walk.nil).IsPath := by
    rw [Walk.isPath_def]; simp [G.ne_of_adj hab]
  have hq : (Walk.cons hbc (Walk.cons hca Walk.nil)).IsPath := by
    rw [Walk.isPath_def]; simp [G.ne_of_adj hbc, G.ne_of_adj hca, (G.ne_of_adj hab).symm]
  have hc : ((Walk.cons hab Walk.nil).append (Walk.cons hbc (Walk.cons hca Walk.nil))).IsCycle :=
    isCycle_append_of_inter hp hq (G.ne_of_adj hab) (by simp)
      (by intro x hx _; simp at hx; exact hx)
  refine isGoodVertex_of_three_subset hc ?_ (G.ne_of_adj hab) (G.ne_of_adj hca).symm
    (G.ne_of_adj hbc) ?_ ?_ ?_
  · rw [mem_support_append_iff]
    simp [G.ne_of_adj hva, G.ne_of_adj hvb, G.ne_of_adj hvc]
  · exact ⟨(mem_support_append_iff _ _ a).2 (Or.inl (by simp)), hva⟩
  · exact ⟨(mem_support_append_iff _ _ b).2 (Or.inl (by simp)), hvb⟩
  · exact ⟨(mem_support_append_iff _ _ c).2 (Or.inr (by simp)), hvc⟩

/-- Map a walk avoiding `none` from `Option V` down to `G` on `V`. -/
def dropNoneWalk {H : SimpleGraph (Option V)} {G : SimpleGraph V}
    (hsub : ∀ x y : V, H.Adj (some x) (some y) → G.Adj x y) :
    ∀ {x y : V} (p : H.Walk (some x) (some y)), (none ∉ p.support) → G.Walk x y
  | _, _, .nil, _ => .nil
  | x, _, .cons (v := some y) h p, hn =>
      .cons (hsub x y h) (dropNoneWalk hsub p (fun hm => hn (by simp [hm])))
  | _, _, .cons (v := none) _ _, hn => (hn (by simp)).elim

/-- Helper on arbitrary endpoints matching `some x`, `some y`. -/
lemma dropNoneWalk_aux {H : SimpleGraph (Option V)} {G : SimpleGraph V}
    (hsub : ∀ x y : V, H.Adj (some x) (some y) → G.Adj x y)
    {u w : Option V} (p : H.Walk u w) (hn : none ∉ p.support) :
    ∀ (x y : V) (_ : u = some x) (_ : w = some y),
      ∃ q : G.Walk x y, q.support.map some = p.support ∧ q.edges.map (Sym2.map some) = p.edges ∧
        q.length = p.length := by
  induction p with
  | nil =>
    intro x y hx hy
    have hxy : x = y := Option.some.inj (hx.symm.trans hy)
    subst hxy
    exact ⟨.nil, by simp [hx], by simp, rfl⟩
  | cons h p ih =>
    rename_i a b c
    intro x y ha hc
    cases b with
    | none => exact (hn (by simp)).elim
    | some z =>
      subst ha
      obtain ⟨q, hqs, hqe, hql⟩ := ih (fun hm => hn (by simp [hm])) z y rfl hc
      exact ⟨.cons (hsub x z h) q, by simp [hqs], by simp [hqe], by simp [hql]⟩

lemma exists_dropNoneWalk {H : SimpleGraph (Option V)} {G : SimpleGraph V}
    (hsub : ∀ x y : V, H.Adj (some x) (some y) → G.Adj x y)
    {x y : V} (p : H.Walk (some x) (some y)) (hn : none ∉ p.support) :
    ∃ q : G.Walk x y,
      q.support.map some = p.support ∧ q.edges.map (Sym2.map some) = p.edges ∧
      q.length = p.length ∧ (p.IsPath → q.IsPath) ∧ (∀ (h : x = y), (h ▸ p).IsCycle → (h ▸ q).IsCycle) := by
  obtain ⟨q, hqs, hqe, hql⟩ := dropNoneWalk_aux hsub p hn x y rfl rfl
  refine ⟨q, hqs, hqe, hql, ?_, ?_⟩
  · intro hp
    rw [Walk.isPath_def]
    exact List.Nodup.of_map some (by rw [hqs]; exact hp.support_nodup)
  · intro hxy hc
    subst hxy
    rw [Walk.isCycle_def]
    refine ⟨⟨List.Nodup.of_map (Sym2.map some) (by rw [hqe]; exact hc.isTrail.edges_nodup)⟩, ?_, ?_⟩
    · intro hnil
      have : q.length = 0 := by simp [hnil]
      rw [hql] at this
      exact hc.ne_nil (by cases p with | nil => rfl | cons _ _ => simp at this)
    · exact List.Nodup.of_map some (by rw [List.map_tail, hqs]; exact hc.support_nodup)

/-- Given a cycle `c` and a vertex `z ∈ c.support`, split `c` at `z` into two distinct neighbors
`x, y` of `z` and a path `p : G.Walk x y` avoiding `z` such that `c.support` consists precisely of
`z` and `p.support`. -/
lemma cycle_split_at_vertex {G : SimpleGraph V} {u z : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hz : z ∈ c.support) :
    ∃ (x y : V) (p : G.Walk x y),
      x ≠ y ∧ G.Adj z x ∧ G.Adj z y ∧ p.IsPath ∧ z ∉ p.support ∧ 1 ≤ p.length ∧
      (∀ w, w ∈ c.support ↔ w = z ∨ w ∈ p.support) ∧
      (∀ e ∈ p.edges, e ∈ c.edges) := by
  classical
  let c' : G.Walk z z := c.rotate z hz
  have hc' : c'.IsCycle := hc.rotate hz
  have hsup : ∀ w, w ∈ c'.support ↔ w ∈ c.support := fun w => Walk.mem_support_rotate_iff c z hz
  have hedg : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e =>
    (Walk.rotate_edges c z hz).perm.mem_iff
  cases h : c' with
  | nil => exact (hc'.ne_nil h).elim
  | cons hzx rest =>
    rename_i x
    have hrest_ne : ¬ rest.Nil := by
      intro hr
      cases hr
      have : c'.length = 1 := by simp [h]
      have := hc'.three_le_length; omega
    cases hrev : rest.reverse with
    | nil =>
      have : rest.length = 0 := by
        have := congrArg Walk.length hrev
        simp only [Walk.length_reverse, Walk.length_nil] at this; exact this
      exact (hrest_ne (Walk.length_eq_zero_iff.1 this)).elim
    | cons hzy qrev =>
      rename_i y
      let p : G.Walk x y := qrev.reverse
      have hrest_eq : rest = p.concat hzy.symm := by
        have := congrArg Walk.reverse hrev
        simp only [Walk.reverse_reverse, Walk.reverse_cons] at this
        rw [Walk.concat_eq_append]; simpa [p] using this
      have hrest_nd : rest.support.Nodup := by
        have htail : c'.support.tail = rest.support := by simp [h]
        exact htail ▸ hc'.support_nodup
      have hp_nd : p.support.Nodup := by
        rw [hrest_eq, Walk.support_concat, List.nodup_append] at hrest_nd; exact hrest_nd.1
      have hz_np : z ∉ p.support := by
        rw [hrest_eq, Walk.support_concat, List.nodup_append] at hrest_nd
        exact fun hm => hrest_nd.2.2 z hm z (by simp) rfl
      have hxy : x ≠ y := by
        intro heq; subst heq
        have hp_len : p.length = 0 := by
          cases hp_c : p with
          | nil => rfl
          | cons _ q' =>
            rw [hp_c, Walk.support_cons, List.nodup_cons] at hp_nd
            exact (hp_nd.1 (Walk.end_mem_support q')).elim
        have : c'.length = 2 := by simp [h, hrest_eq, hp_len]
        have := hc'.three_le_length; omega
      have hp_len : 1 ≤ p.length := by
        by_contra h0
        have hzero : p.length = 0 := by omega
        exact hxy (Walk.eq_of_length_eq_zero hzero)
      refine ⟨x, y, p, hxy, hzx, hzy, (Walk.isPath_def p).2 hp_nd, hz_np, hp_len, ?_, ?_⟩
      · intro w
        rw [← hsup w, h, Walk.support_cons, List.mem_cons, hrest_eq, Walk.support_concat,
          List.mem_append, List.mem_singleton]
        tauto
      · intro e he
        rw [← hedg e, h, Walk.edges_cons, List.mem_cons, hrest_eq, Walk.edges_concat,
          List.concat_eq_append, List.mem_append, List.mem_singleton]
        exact Or.inr (Or.inl he)

/-- Given a cycle `c` and an edge `s(a, b) ∈ c.edges`, split `c` into the single edge `s(a, b)`
and a path `p : G.Walk b a` avoiding `s(a, b)` with the same vertex support as `c`. -/
lemma cycle_split_at_edge {G : SimpleGraph V} {u a b : V}
    {c : G.Walk u u} (hc : c.IsCycle) (he : s(a, b) ∈ c.edges) :
    ∃ (p : G.Walk b a),
      p.IsPath ∧ s(a, b) ∉ p.edges ∧ 2 ≤ p.length ∧
      (∀ w, w ∈ p.support ↔ w ∈ c.support) ∧
      (∀ e ∈ p.edges, e ∈ c.edges) := by
  classical
  have ha : a ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
  let c' : G.Walk a a := c.rotate a ha
  have hc' : c'.IsCycle := hc.rotate ha
  have hsup : ∀ w, w ∈ c'.support ↔ w ∈ c.support := fun w => Walk.mem_support_rotate_iff c a ha
  have hedg : ∀ e, e ∈ c'.edges ↔ e ∈ c.edges := fun e =>
    (Walk.rotate_edges c a ha).perm.mem_iff
  have he' : s(a, b) ∈ c'.edges := (hedg _).2 he
  cases h : c' with
  | nil => exact (hc'.ne_nil h).elim
  | cons hax rest =>
    rename_i x
    have hrest_ne : ¬ rest.Nil := by
      intro hr
      cases hr
      have : c'.length = 1 := by simp [h]
      have := hc'.three_le_length; omega
    cases hrev : rest.reverse with
    | nil =>
      have : rest.length = 0 := by
        have := congrArg Walk.length hrev
        simp only [Walk.length_reverse, Walk.length_nil] at this; exact this
      exact (hrest_ne (Walk.length_eq_zero_iff.1 this)).elim
    | cons hay qrev =>
      rename_i y
      let q : G.Walk x y := qrev.reverse
      have hrest_eq : rest = q.concat hay.symm := by
        have := congrArg Walk.reverse hrev
        simp only [Walk.reverse_reverse, Walk.reverse_cons] at this
        rw [Walk.concat_eq_append]; simpa [q] using this
      have hc'_eq : c' = Walk.cons hax (q.concat hay.symm) := by rw [h, hrest_eq]
      have hrest_nd : rest.support.Nodup := by
        have htail : c'.support.tail = rest.support := by simp [h]
        exact htail ▸ hc'.support_nodup
      have hq_nd : q.support.Nodup := by
        rw [hrest_eq, Walk.support_concat, List.nodup_append] at hrest_nd; exact hrest_nd.1
      have ha_nq : a ∉ q.support := by
        rw [hrest_eq, Walk.support_concat, List.nodup_append] at hrest_nd
        exact fun hm => hrest_nd.2.2 a hm a (by simp) rfl
      have hc'_edg_nd : c'.edges.Nodup := hc'.isTrail.edges_nodup
      have hlen3 : 3 ≤ c'.length := hc'.three_le_length
      have hq_len : 1 ≤ q.length := by
        rw [hc'_eq, Walk.length_cons, Walk.length_concat] at hlen3; omega
      have hcase : b = x ∨ b = y := by
        rw [hc'_eq, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append, List.mem_cons,
          List.mem_append, List.mem_singleton] at he'
        rcases he' with h1 | h2 | h3
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, hbx⟩ | ⟨hab, _⟩
          · exact Or.inl hbx
          · exact (G.ne_of_adj hax (hab ▸ rfl)).elim
        · exact (ha_nq (Walk.fst_mem_support_of_mem_edges q h2)).elim
        · rw [Sym2.eq_iff] at h3
          rcases h3 with ⟨hay', _⟩ | ⟨_, hby⟩
          · exact (G.ne_of_adj hay hay').elim
          · exact Or.inr hby
      rcases hcase with rfl | rfl
      · refine ⟨rest, (Walk.isPath_def rest).2 hrest_nd, ?_, ?_, ?_, ?_⟩
        · rw [h, Walk.edges_cons, List.nodup_cons] at hc'_edg_nd; exact hc'_edg_nd.1
        · rw [h, Walk.length_cons] at hlen3; omega
        · intro w
          rw [← hsup w, h, Walk.support_cons, List.mem_cons]
          exact ⟨Or.inr, fun hw => hw.elim (fun hwa => hwa ▸ Walk.end_mem_support rest) id⟩
        · intro e he0
          rw [← hedg e, h, Walk.edges_cons, List.mem_cons]; exact Or.inr he0
      · have hqrev_eq : qrev = q.reverse := by simp [q]
        have hqrev_nd : qrev.support.Nodup := by
          rw [hqrev_eq, Walk.support_reverse]; exact List.nodup_reverse.2 hq_nd
        have hp_path : (qrev.concat hax.symm).IsPath := by
          rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
          refine ⟨hqrev_nd, List.nodup_singleton a, fun z hz w hw hzw => ?_⟩
          simp only [List.mem_singleton] at hw; subst hw; subst hzw
          rw [hqrev_eq, Walk.support_reverse, List.mem_reverse] at hz; exact ha_nq hz
        refine ⟨qrev.concat hax.symm, hp_path, ?_, ?_, ?_, ?_⟩
        · intro hmem
          rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hmem
          have hlast_nd : (s(b, a) :: s(a, x) :: q.edges).Nodup := by
            have heq_e : c'.edges = s(a, x) :: (q.edges ++ [s(b, a)]) := by
              rw [hc'_eq, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append]
            rw [heq_e] at hc'_edg_nd
            have hperm : (s(a, x) :: (q.edges ++ [s(b, a)])).Perm
                (s(b, a) :: s(a, x) :: q.edges) :=
              List.Perm.trans (List.Perm.cons _ (List.perm_append_singleton s(b, a) q.edges))
                (List.Perm.swap _ _ _)
            exact hperm.nodup_iff.1 hc'_edg_nd
          rw [List.nodup_cons] at hlast_nd
          rw [Sym2.eq_swap] at hmem
          rcases hmem with hq_m | heq_ax
          · rw [hqrev_eq, Walk.edges_reverse, List.mem_reverse] at hq_m
            exact hlast_nd.1 (List.mem_cons_of_mem _ hq_m)
          · exact hlast_nd.1 (by simp [heq_ax])
        · rw [Walk.length_concat, hqrev_eq, Walk.length_reverse]; omega
        · intro w
          rw [Walk.support_concat, List.mem_append, List.mem_singleton, ← hsup w, hc'_eq,
            Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
            List.mem_singleton, hqrev_eq, Walk.support_reverse, List.mem_reverse]
          tauto
        · intro e he0
          rw [← hedg e, hc'_eq, Walk.edges_cons, List.mem_cons, Walk.edges_concat,
            List.concat_eq_append, List.mem_append, List.mem_singleton]
          rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at he0
          rcases he0 with hq_m | rfl
          · rw [hqrev_eq, Walk.edges_reverse, List.mem_reverse] at hq_m
            exact Or.inr (Or.inl hq_m)
          · exact Or.inl Sym2.eq_swap

/-! ### Edge Counting Utilities -/

lemma ncard_edgeSet_eq_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

lemma twice_card_edgeFinset_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V - 1) := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  calc ∑ v : V, G.degree v
      ≤ ∑ _v : V, (Fintype.card V - 1) :=
          Finset.sum_le_sum fun v _ => Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

lemma four_le_of_two_mul_sub_two_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (he : 2 * Fintype.card V - 2 ≤ G.edgeFinset.card) :
    4 ≤ Fintype.card V := by
  have hb := twice_card_edgeFinset_le G
  by_contra h
  have hlt : Fintype.card V = 2 ∨ Fintype.card V = 3 := by omega
  rcases hlt with hcv | hcv <;> rw [hcv] at hb he <;> omega

/-- Edges of `G` with both endpoints in `S`. -/
noncomputable def edgesIn [Fintype V] (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) := by
  classical exact G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)

lemma mem_edgesIn [Fintype V] (G : SimpleGraph V) (S : Finset V) (e : Sym2 V) :
    e ∈ edgesIn G S ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ S := by
  classical simp [edgesIn, SimpleGraph.mem_edgeFinset]

lemma card_edgeFinset_induce_eq_card_edgesIn [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    (G.induce (S : Set V)).edgeFinset.card = (edgesIn G S).card := by
  classical
  refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
  · intro e he
    rw [mem_edgesIn]
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      refine ⟨he, fun z hz => ?_⟩
      change z ∈ s(x.val, y.val) at hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact x.property
      · exact y.property
  · intro _ _ _ _ heq
    exact Sym2.map.injective Subtype.val_injective heq
  · intro e he
    rw [mem_edgesIn] at he
    induction e using Sym2.ind with
    | _ x y =>
      refine ⟨s(⟨x, he.2 x (by simp)⟩, ⟨y, he.2 y (by simp)⟩), ?_, rfl⟩
      rw [SimpleGraph.mem_edgeFinset]
      exact he.1

lemma edgesIn_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    edgesIn G Finset.univ = G.edgeFinset := by
  classical ext e; simp [edgesIn]

lemma edgesIn_inter [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) :
    edgesIn G A ∩ edgesIn G B = edgesIn G (A ∩ B) := by
  ext e
  simp only [Finset.mem_inter, mem_edgesIn]
  constructor
  · rintro ⟨⟨he, hA⟩, ⟨_, hB⟩⟩; exact ⟨he, fun x hx => ⟨hA x hx, hB x hx⟩⟩
  · rintro ⟨he, hAB⟩; exact ⟨⟨he, fun x hx => (hAB x hx).1⟩, ⟨he, fun x hx => (hAB x hx).2⟩⟩

lemma card_edgesIn_singleton [Fintype V] (G : SimpleGraph V) (u : V) :
    (edgesIn G {u}).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_edgesIn] at he
  induction e using Sym2.ind with
  | _ x y =>
    have hx : x = u := by simpa using he.2 x (by simp)
    have hy : y = u := by simpa using he.2 y (by simp)
    exact G.ne_of_adj he.1 (hx.trans hy.symm)

lemma card_edgesIn_pair [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u w : V} (huw : u ≠ w) :
    (edgesIn G {u, w}).card = if G.Adj u w then 1 else 0 := by
  split_ifs with h
  · have : edgesIn G {u, w} = {s(u, w)} := by
      ext e
      rw [mem_edgesIn, Finset.mem_singleton]
      induction e using Sym2.ind with
      | _ x y =>
        constructor
        · rintro ⟨hadj, hm⟩
          have hx := hm x (by simp); have hy := hm y (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hxy := G.ne_of_adj hadj
          rw [Sym2.eq_iff]
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hxy rfl).elim
        · rintro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨h, by simp⟩
          · exact ⟨h.symm, fun z hz => by simp only [Sym2.mem_iff] at hz; simp [hz, or_comm]⟩
    simp [this]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_edgesIn] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hx := he.2 x (by simp); have hy := he.2 y (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hxy := G.ne_of_adj he.1
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact h he.1
      · exact h he.1.symm
      · exact hxy rfl

lemma card_edgesIn_union_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V)
    (hcov : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) :
    (edgesIn G (A ∪ B)).card + (edgesIn G (A ∩ B)).card =
      (edgesIn G A).card + (edgesIn G B).card := by
  have hun : edgesIn G A ∪ edgesIn G B = edgesIn G (A ∪ B) := by
    ext e
    simp only [Finset.mem_union, mem_edgesIn]
    induction e using Sym2.ind with
    | _ x y =>
      constructor
      · rintro (⟨he, hA⟩ | ⟨he, hB⟩)
        · exact ⟨he, fun z hz => Or.inl (hA z hz)⟩
        · exact ⟨he, fun z hz => Or.inr (hB z hz)⟩
      · rintro ⟨he, _⟩
        rcases hcov x y he with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl ⟨he, fun z hz => by
            rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩
        · exact Or.inr ⟨he, fun z hz => by
            rw [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption⟩
  rw [← hun, ← edgesIn_inter]
  exact Finset.card_union_add_card_inter (edgesIn G A) (edgesIn G B)

lemma card_edgesIn_erase [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    (edgesIn G (Finset.univ.erase v)).card + G.degree v = G.edgeFinset.card := by
  have hpart : G.edgeFinset.filter (fun e => v ∈ e) ∪ edgesIn G (Finset.univ.erase v) =
      G.edgeFinset := by
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, mem_edgesIn, SimpleGraph.mem_edgeFinset,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      by_cases hv : v ∈ e
      · exact Or.inl ⟨he, hv⟩
      · exact Or.inr ⟨he, fun x hx hxv => hv (hxv ▸ hx)⟩
  have hdisj : Disjoint (G.edgeFinset.filter (fun e => v ∈ e))
      (edgesIn G (Finset.univ.erase v)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [Finset.mem_filter, mem_edgesIn, Finset.mem_erase] at he1 he2
    exact (he2.2 v he1.2).1 rfl
  have hinc : (G.edgeFinset.filter (fun e => v ∈ e)).card = G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree v]
    congr 1; ext e
    simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_edgeFinset,
      SimpleGraph.incidenceSet, and_comm]
  rw [← hpart, Finset.card_union_of_disjoint hdisj, hinc, add_comm]

/-- Adding a single edge `s(a, b)` to `G`. -/
def addEdge (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}

lemma addEdge_adj {G : SimpleGraph V} {a b x y : V} :
    (addEdge G a b).Adj x y ↔ G.Adj x y ∨ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧ x ≠ y := by
  simp [addEdge, SimpleGraph.fromEdgeSet_adj]

lemma le_addEdge (G : SimpleGraph V) (a b : V) : G ≤ addEdge G a b := le_sup_left

lemma card_edgeSet_ncard_addEdge [Fintype V] (G : SimpleGraph V)
    {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b) :
    (addEdge G a b).edgeSet.ncard = G.edgeSet.ncard + 1 := by
  classical
  have : (addEdge G a b).edgeFinset = insert s(a, b) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_insert, addEdge_adj, Sym2.eq_iff,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro (h | ⟨h, _⟩); exact Or.inr h; exact Or.inl h
      · rintro (h | h)
        · refine Or.inr ⟨h, ?_⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        · exact Or.inl h
  rw [ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset, this,
    Finset.card_insert_of_notMem]
  simpa [SimpleGraph.mem_edgeFinset] using hnadj

/-- Adding a new apex vertex `none : Option V` adjacent to `a, b, c`. -/
def addApex (G : SimpleGraph V) (a b c : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some u, some w => G.Adj u w
    | none, some w => w = a ∨ w = b ∨ w = c
    | some u, none => u = a ∨ u = b ∨ u = c
    | none, none => False
  symm := ⟨fun x y => by
    cases x <;> cases y
    · exact id
    · exact id
    · exact id
    · exact fun h => G.symm.symm _ _ h⟩
  loopless := ⟨fun x => by
    cases x with
    | none => exact id
    | some u => exact G.loopless.irrefl u⟩

lemma card_edgeSet_ncard_addApex [Fintype V] (G : SimpleGraph V)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (addApex G a b c).edgeSet.ncard = G.edgeSet.ncard + 3 := by
  classical
  have hdeg : (addApex G a b c).degree none = 3 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : (addApex G a b c).neighborFinset none = {some a, some b, some c} := by
      ext x; rw [SimpleGraph.mem_neighborFinset]; cases x <;> simp [addApex]
    rw [this]; simp [hab, hac, hbc]
  have hdel := card_edgesIn_erase (addApex G a b c) none
  rw [hdeg] at hdel
  have hind : (edgesIn (addApex G a b c) (Finset.univ.erase none)).card = G.edgeFinset.card := by
    refine Finset.card_bij (fun e _ => e.map (fun x => x.getD a)) ?_ ?_ ?_
    · intro e he
      rw [mem_edgesIn] at he
      induction e using Sym2.ind with
      | _ x y =>
        cases x <;> cases y
        · simp [addApex] at he
        · exact ((Finset.mem_erase.1 (he.2 none (by simp))).1 rfl).elim
        · exact ((Finset.mem_erase.1 (he.2 none (by simp))).1 rfl).elim
        · simpa [SimpleGraph.mem_edgeFinset, addApex] using he.1
    · intro e₁ he₁ e₂ he₂ heq
      rw [mem_edgesIn] at he₁ he₂
      induction e₁ using Sym2.ind with | _ x₁ y₁ =>
      induction e₂ using Sym2.ind with | _ x₂ y₂ =>
      cases x₁ with | none => exact ((Finset.mem_erase.1 (he₁.2 none (by simp))).1 rfl).elim | some x₁ =>
      cases y₁ with | none => exact ((Finset.mem_erase.1 (he₁.2 none (by simp))).1 rfl).elim | some y₁ =>
      cases x₂ with | none => exact ((Finset.mem_erase.1 (he₂.2 none (by simp))).1 rfl).elim | some x₂ =>
      cases y₂ with | none => exact ((Finset.mem_erase.1 (he₂.2 none (by simp))).1 rfl).elim | some y₂ =>
      simpa [Sym2.eq_iff] using heq
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        refine ⟨s(some x, some y), ?_, by simp⟩
        rw [mem_edgesIn]
        exact ⟨by simpa [SimpleGraph.mem_edgeFinset, addApex] using he, by simp⟩
  rw [ncard_edgeSet_eq_card_edgeFinset, ncard_edgeSet_eq_card_edgeFinset]
  omega

/-- Delete arbitrary edges from `G` to obtain a spanning subgraph with exactly `k` edges. -/
lemma exists_le_with_card_edgeFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeSet.ncard = k := by
  classical
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hk
  refine ⟨SimpleGraph.fromEdgeSet (s : Set (Sym2 V)), ?_, ?_⟩
  · intro x y hxy
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    exact SimpleGraph.mem_edgeFinset.1 (hs hxy.1)
  · have heq : (SimpleGraph.fromEdgeSet (s : Set (Sym2 V))).edgeSet = (s : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe]
      exact ⟨fun h => h.1, fun h =>
        ⟨h, G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.1 (hs h))⟩⟩
    rw [heq, Set.ncard_coe_finset, hcard]

/-- Sum of degrees `≤ 4 * n - 4` guarantees a vertex of degree `≤ 3`. -/
lemma exists_degree_le_three [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : Nonempty V) (he : G.edgeFinset.card ≤ 2 * Fintype.card V - 2) :
    ∃ v : V, G.degree v ≤ 3 := by
  by_contra h
  push Not at h
  have hsum : 4 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc 4 * Fintype.card V = ∑ _v : V, 4 := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => h v
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 hne
  omega

/-- Base case `n = 4`: every graph on 4 vertices with at least 6 edges is `K_4`, so all 4 vertices
are good. -/
lemma card_goodSet_eq_four_of_card_eq_four [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 4) (he : 2 * 4 - 2 ≤ G.edgeFinset.card) :
    4 ≤ (goodSet G).card := by
  classical
  have htop : G = ⊤ := by
    have htop_card : (⊤ : SimpleGraph V).edgeFinset.card = 6 := by
      have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = 3 := fun v => by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
          ext x; simp [ne_comm]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
      have hsum : ∑ v : V, (⊤ : SimpleGraph V).degree v = 12 := by
        simp [hdeg, hcard]
      have hhs := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
      rw [hsum] at hhs
      have hcard_eq : (⊤ : SimpleGraph V).edgeFinset.card =
          (@SimpleGraph.edgeFinset V ⊤ (Fintype.ofFinite _)).card := by
        congr 1; ext e; simp
      have hhs' : 2 * (⊤ : SimpleGraph V).edgeFinset.card = 12 := by
        calc 2 * (⊤ : SimpleGraph V).edgeFinset.card
            = 2 * (⊤ : SimpleGraph V).edgeSet.ncard := by
                rw [ncard_edgeSet_eq_card_edgeFinset]
          _ = 12 := by
                have := (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges
                rw [← ncard_edgeSet_eq_card_edgeFinset] at this
                rw [← this]; exact hsum
      omega
    have hsub_top : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := fun e he' => by
      rw [SimpleGraph.mem_edgeFinset] at he' ⊢
      induction e using Sym2.ind with
      | _ x y => exact G.ne_of_adj he'
    have hle_top : G.edgeFinset.card ≤ (⊤ : SimpleGraph V).edgeFinset.card :=
      Finset.card_le_card hsub_top
    have heq_set : G.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub_top (by omega)
    ext x y
    constructor
    · intro h; exact G.ne_of_adj h
    · intro hxy
      exact SimpleGraph.mem_edgeFinset.1 (by
        rw [heq_set, SimpleGraph.mem_edgeFinset]; exact show s(x, y) ∈ (⊤ : SimpleGraph V).edgeSet from hxy)
  subst htop
  have hall : goodSet (⊤ : SimpleGraph V) = Finset.univ := by
    ext v
    simp only [mem_goodSet, Finset.mem_univ, iff_true]
    have hrem : (Finset.univ.erase v).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
    rcases Finset.card_eq_three.1 hrem with ⟨a, b, c, hab, hac, hbc, hEq⟩
    have ha_m : a ∈ Finset.univ.erase v := hEq.symm ▸ (Finset.mem_insert_self a {b, c})
    have hb_m : b ∈ Finset.univ.erase v := hEq.symm ▸ (by simp)
    have hc_m : c ∈ Finset.univ.erase v := hEq.symm ▸ (by simp)
    exact isGoodVertex_of_triangle (Finset.mem_erase.1 ha_m).1.symm
      (Finset.mem_erase.1 hb_m).1.symm (Finset.mem_erase.1 hc_m).1.symm hab hbc hac.symm
  rw [hall, Finset.card_univ, hcard]

/-! ### Universal Lifting Lemmas for Good Vertices -/

/-- Replacing an edge `s(a, b)` in `G'` by a path `r` in `G` whose internal vertices avoid the
image of `V` lifts any good vertex `v ∉ {a, b}` of `G'` to a good vertex `f v` of `G`. -/
lemma isGoodVertex_replace_edge {G' : SimpleGraph V} {G : SimpleGraph W}
    (f : V ↪ W) {a b v : V}
    (hsub : ∀ x y : V, G'.Adj x y → s(x, y) ≠ s(a, b) → G.Adj (f x) (f y))
    (hab : a ≠ b) (hv : IsGoodVertex G' v)
    (hva : v ≠ a) (hvb : v ≠ b)
    (r : G.Walk (f a) (f b)) (hr : r.IsPath)
    (hr_int : ∀ x ∈ r.support, ∀ y : V, x = f y → y = a ∨ y = b) :
    IsGoodVertex G (f v) := by
  classical
  rcases hv with ⟨u, c, hc, hnv, s, hs, hsw⟩
  have liftAvoid : ∀ {x y : V} (p : G'.Walk x y), s(a, b) ∉ p.edges →
      ∃ q : G.Walk (f x) (f y),
        q.support = p.support.map f ∧ q.edges = p.edges.map (Sym2.map f) ∧
        q.length = p.length ∧ (p.IsPath → q.IsPath) := by
    intro x y p hp
    induction p with
    | nil => exact ⟨.nil, by simp, by simp, rfl, fun _ => Walk.IsPath.nil⟩
    | cons h p ih =>
      rename_i x₀ x₁ x₂
      have hne_e : s(x₀, x₁) ≠ s(a, b) := fun heq => hp (by simp [heq])
      have hnot : s(a, b) ∉ p.edges := fun hm => hp (by simp [hm])
      obtain ⟨q, hqs, hqe, hql, hqp⟩ := ih hnot
      refine ⟨.cons (hsub x₀ x₁ h hne_e) q, by simp [hqs], by simp [hqe], by simp [hql], fun hpath => ?_⟩
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hpath ⊢
      refine ⟨?_, (hqp ((Walk.isPath_def _).2 hpath.2)).support_nodup⟩
      rw [hqs, List.mem_map]
      rintro ⟨z, hz, hfz⟩
      exact hpath.1 (f.injective hfz ▸ hz)
  by_cases hec : s(a, b) ∈ c.edges
  · obtain ⟨p, hp, hnp, hp_len, hp_sup, _⟩ := cycle_split_at_edge hc hec
    obtain ⟨q, hqs, _, hql, hqp⟩ := liftAvoid p hnp
    have hq_path : q.IsPath := hqp hp
    have hr_len : 1 ≤ r.length := by
      by_contra h0; have : r.length = 0 := by omega
      exact f.injective.ne hab (Walk.eq_of_length_eq_zero this)
    have hc_new : (r.append q).IsCycle := by
      refine isCycle_append_of_inter hr hq_path (f.injective.ne hab) (by omega) ?_
      intro x hxr hxq
      rw [hqs, List.mem_map] at hxq
      rcases hxq with ⟨y, _, rfl⟩
      rcases hr_int (f y) hxr y rfl with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨f a, r.append q, hc_new, ?_, s.image f, ?_, ?_⟩
    · rw [mem_support_append_iff]
      rintro (hvr | hvq)
      · rcases hr_int (f v) hvr v rfl with rfl | rfl <;> contradiction
      · rw [hqs, List.mem_map] at hvq
        rcases hvq with ⟨y, hy, hfy⟩
        have hyv : y = v := f.injective hfy
        subst hyv
        exact hnv ((hp_sup y).1 hy)
    · rw [Finset.card_image_of_injective _ f.injective, hs]
    · intro w hw
      rcases Finset.mem_image.1 hw with ⟨w', hw', rfl⟩
      obtain ⟨hm, hadj⟩ := hsw w' hw'
      have hne_e : s(v, w') ≠ s(a, b) := by
        intro heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      refine ⟨(mem_support_append_iff r q (f w')).2 (Or.inr ?_), hsub v w' hadj hne_e⟩
      rw [hqs]; exact List.mem_map_of_mem ((hp_sup w').2 hm)
  · obtain ⟨q, hqs, hqe, hql, _⟩ := liftAvoid c hec
    have hqc : q.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, ?_, ?_⟩
      · rw [hqe]; exact hc.isTrail.edges_nodup.map (Sym2.map.injective f.injective)
      · intro hnil
        have : q.length = 0 := by simp [hnil]
        rw [hql] at this
        exact hc.ne_nil (by cases c with | nil => rfl | cons _ _ => simp at this)
      · have : q.support.tail = c.support.tail.map f := by rw [hqs, List.map_tail]
        rw [this]; exact hc.support_nodup.map f.injective
    refine ⟨f u, q, hqc, ?_, s.image f, ?_, ?_⟩
    · rw [hqs, List.mem_map]; rintro ⟨y, hy, hfy⟩
      have hyv : y = v := f.injective hfy; subst hyv; exact hnv hy
    · rw [Finset.card_image_of_injective _ f.injective, hs]
    · intro w hw
      rcases Finset.mem_image.1 hw with ⟨w', hw', rfl⟩
      obtain ⟨hm, hadj⟩ := hsw w' hw'
      have hne_e : s(v, w') ≠ s(a, b) := by
        intro heq; rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      exact ⟨by rw [hqs]; exact List.mem_map_of_mem hm, hsub v w' hadj hne_e⟩

/-- Lifting a good vertex `some v` (`v ∉ {a, b, c}`) from `addApex G a b c` to a target graph
`Gbig` containing an embedded copy `f : V ↪ W` of `G` plus paths between `f x` and `f y`
(for distinct `x, y ∈ {a, b, c}`) avoiding `f '' V` internally. -/
lemma isGoodVertex_of_add_apex {G : SimpleGraph V} {Gbig : SimpleGraph W}
    (f : V ↪ W) (hsub : ∀ x y : V, G.Adj x y → Gbig.Adj (f x) (f y))
    {a b c v : V} (hv : IsGoodVertex (addApex G a b c) (some v))
    (hva : v ≠ a) (hvb : v ≠ b) (hvc : v ≠ c)
    (hpaths : ∀ x y : V, x ≠ y → (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
      ∃ r : Gbig.Walk (f x) (f y), r.IsPath ∧ 2 ≤ r.length ∧
        ∀ z ∈ r.support, ∀ w : V, z = f w → w = x ∨ w = y) :
    IsGoodVertex Gbig (f v) := by
  classical
  rcases hv with ⟨u, cy, hcy, hnv, s, hs, hsw⟩
  have hns : none ∉ s := fun hm => by
    have hadj : (addApex G a b c).Adj (some v) none := (hsw none hm).2
    rcases hadj with rfl | rfl | rfl <;> contradiction
  let s' : Finset V := s.filterMap id (by
    intro o₁ o₂ x hx₁ hx₂; cases o₁ <;> cases o₂ <;> simp_all)
  have hs'_map : s'.image some = s := by
    ext x; cases x with
    | none => simp [s', hns]
    | some y => simp [s']
  have hs'_card : s'.card = 3 := by
    rw [← Finset.card_image_of_injective s' (Option.some_injective V), hs'_map, hs]
  have hs'_adj : ∀ w ∈ s', some w ∈ cy.support ∧ G.Adj v w := fun w hw => by
    have hmem : some w ∈ s := by rw [← hs'_map]; exact Finset.mem_image_of_mem some hw
    exact hsw (some w) hmem
  by_cases hnone : none ∈ cy.support
  · obtain ⟨ox, oy, p, hoxy, hnx, hny, hp_path, hnn, hp_len, hsup, _⟩ :=
      cycle_split_at_vertex hcy hnone
    cases ox with
    | none => exact ((addApex G a b c).loopless.irrefl none hnx).elim
    | some x =>
      cases oy with
      | none => exact ((addApex G a b c).loopless.irrefl none hny).elim
      | some y =>
        have hxy : x ≠ y := fun heq => hoxy (by simp [heq])
        obtain ⟨q0, hqs0, _, hql0, hqp0, _⟩ :=
          exists_dropNoneWalk (fun u w h => h) p hnn
        have hq0_path : q0.IsPath := hqp0 hp_path
        let hom : G →g Gbig := ⟨f, fun h => hsub _ _ h⟩
        let q : Gbig.Walk (f x) (f y) := q0.map hom
        have hq_path : q.IsPath := (Walk.isPath_map_iff_of_injective f.injective).2 hq0_path
        have hq_len : q.length = p.length := by simp [q, hql0]
        obtain ⟨r, hr_path, hr_len, hr_int⟩ := hpaths y x hxy.symm hny hnx
        have hcy_new : (q.append r).IsCycle := by
          refine isCycle_append_of_inter hq_path hr_path (f.injective.ne hxy) (by omega) ?_
          intro z hzq hzr
          have hzq' : z ∈ q0.support.map hom := by simpa [q, Walk.support_map] using hzq
          rw [List.mem_map] at hzq'
          rcases hzq' with ⟨w, _, rfl⟩
          rcases hr_int (hom w) hzr w rfl with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        refine ⟨f x, q.append r, hcy_new, ?_, s'.image f, ?_, ?_⟩
        · rw [mem_support_append_iff]
          rintro (hvq | hvr)
          · have hvq' : hom v ∈ q0.support.map hom := by
              change f v ∈ q.support at hvq
              rw [show q.support = q0.support.map hom from Walk.support_map _ _] at hvq
              exact hvq
            rw [List.mem_map] at hvq'
            rcases hvq' with ⟨w, hw, hfw⟩
            have hwv : w = v := f.injective hfw; subst hwv
            have hmp : some w ∈ p.support := by rw [← hqs0]; exact List.mem_map_of_mem hw
            exact hnv ((hsup (some w)).2 (Or.inr hmp))
          · rcases hr_int (f v) hvr v rfl with rfl | rfl
            · rcases hny with rfl | rfl | rfl <;> contradiction
            · rcases hnx with rfl | rfl | rfl <;> contradiction
        · rw [Finset.card_image_of_injective _ f.injective, hs'_card]
        · intro w hw
          rcases Finset.mem_image.1 hw with ⟨w', hw', rfl⟩
          obtain ⟨hm, hadj⟩ := hs'_adj w' hw'
          have hmp : some w' ∈ p.support := by
            rcases (hsup (some w')).1 hm with h0 | h1
            · simp at h0
            · exact h1
          have hmq0 : w' ∈ q0.support := by
            rw [← hqs0, List.mem_map] at hmp
            rcases hmp with ⟨z, hz, hz_eq⟩
            exact (Option.some.inj hz_eq) ▸ hz
          exact ⟨(mem_support_append_iff q r (f w')).2
              (Or.inl (by change hom w' ∈ q.support; rw [show q.support = q0.support.map hom from Walk.support_map _ _]; exact List.mem_map_of_mem hmq0)),
            hsub v w' hadj⟩
  · cases u with
    | none => exact (hnone (Walk.start_mem_support cy)).elim
    | some u₀ =>
      obtain ⟨cy0, hqs0, _, _, _, hcy0_fn⟩ :=
        exists_dropNoneWalk (fun x y h => h) cy hnone
      have hcy0 : cy0.IsCycle := hcy0_fn rfl hcy
      have hgv : IsGoodVertex G v := by
        refine ⟨u₀, cy0, hcy0, ?_, s', hs'_card, ?_⟩
        · intro hmv; exact hnv (by rw [← hqs0]; exact List.mem_map_of_mem hmv)
        · intro w hw
          obtain ⟨hm, ha⟩ := hs'_adj w hw
          rw [← hqs0, List.mem_map] at hm
          rcases hm with ⟨z, hz, hz_eq⟩
          exact ⟨(Option.some.inj hz_eq) ▸ hz, ha⟩
      exact isGoodVertex_of_embedding ⟨f, fun h => hsub _ _ h⟩ f.injective hgv

end Erdos916Proofs
