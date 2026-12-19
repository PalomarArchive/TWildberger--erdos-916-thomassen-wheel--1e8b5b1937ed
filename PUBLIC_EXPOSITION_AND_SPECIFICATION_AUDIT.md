# Public Exposition and Specification Audit: Erdős Problem #916 (Thomassen 1974)

- **Formalization Author:** Tyler Wildberger
- **Target Problem:** Erdős Problem #916 (`FormalConjectures/ErdosProblems/916.lean` in `google-deepmind/formal-conjectures`)
- **Mathematical Source:** Carsten Thomassen, *"A minimal condition implying a special $K_4$-subdivision in a graph"*, *Archiv der Mathematik* 25 (1974), 210–215; M. E. Watkins & D. M. Mesner, *"Cycles and Connectivity in Graphs"*, *Canadian Journal of Mathematics* 19 (1967), 1319–1328.
- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib Revision:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **License:** Apache-2.0

---

## 1. Statement Fidelity Audit

The theorem in both `Challenge.lean` and `Solution.lean` matches `FormalConjectures/ErdosProblems/916.lean` token-for-token inside `namespace Erdos916`:

```lean
open SimpleGraph

namespace Erdos916

theorem erdos_916 :
    ∀ n ≥ 2, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.edgeSet.ncard = 2 * n - 2 →
        ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ ∃ v ∉ c.support,
          ∃ s : Finset V, s.card = 3 ∧ ∀ w ∈ s, w ∈ c.support ∧ G.Adj v w := by
  exact Erdos916Proofs.erdos_916_proof

end Erdos916
```

`diff -u Challenge.lean Solution.lean` confirms that inside `namespace Erdos916`, the only difference is replacing `sorry` with `exact Erdos916Proofs.erdos_916_proof`. `Audit.lean` programmatically enforces this exact prefix match at elaboration time by checking that `Solution.lean`'s `namespace Erdos916` block starts verbatim with `Challenge.lean`'s `namespace Erdos916` declaration prefix up to `:= by`.

- **Universe polymorphism:** Matches upstream verbatim (`V : Type`).
- **Edge cases ($n = 2, 3$):** For $n \in \{2, 3\}$, a simple graph has at most $\binom{n}{2} < 2n - 2$ edges ($1 < 2$ and $3 < 4$), so `erdos_916_proof` eliminates $n < 4$ directly via `twice_card_edgeFinset_le`.
- **Non-vacuity:** For $n \ge 4$, `IsGoodVertex G v` asserts the existence of a cycle `c` (`c.IsCycle`), an external vertex `v ∉ c.support`, and a 3-element `Finset V` of cycle vertices all adjacent to `v`.

---

## 2. Proof Architecture and Mathematical Exposition

Call a vertex $v \in V(G)$ **good** (`IsGoodVertex G v`) if there exist a cycle $c$ in $G$ avoiding $v$ and three distinct vertices on $c$ adjacent to $v$. Write `goodSet G` for the finset of good vertices of $G$.

### 2.1 Strong-Induction Invariant (`IndHypFull n`)

By strong induction on $n$ (`thomassen_ind : ∀ n : ℕ, IndHypFull n`), for every finite simple graph $H$ on $|W| < n$ vertices:

1. **`P1`:** If $|W| \ge 4$ and $e(H) \ge 2|W| - 2$, then $|\mathrm{goodSet}(H)| \ge 4$.
2. **`P1_indep`:** If $H$ is 3-connected, $|W| \ge 5$, and $e(H) = 2|W| - 2$, then either $|\mathrm{goodSet}(H)| \ge 5$ or $\mathrm{goodSet}(H)$ is an independent set in $H$.
3. **`P2`:** If $H$ is 3-connected, $|W| \ge 5$, $e(H) = 2|W| - 2$, and $\deg_H(z) = 3$, then there exists a good vertex of $H$ outside $\{z\} \cup N_H(z)$.
4. **`P_dense`:** If $|W| \ge 5$ and $e(H) \ge 2|W| - 1$, then $|\mathrm{goodSet}(H)| \ge 5$.

The main theorem `erdos_916_proof` follows immediately from `P1` applied to `thomassen_ind (Fintype.card V + 1)`.

### 2.2 Non-3-Connected Reduction (`good_of_not_three_conn`, `five_good_of_card_five`)

- Base cases: $|W| = 4$ with $e \ge 6$ is $K_4$, so all 4 vertices are good (`card_goodSet_eq_four_of_card_eq_four`). For $|W| = 5$ with $e \ge 9$ ($K_5 - e$ or $K_5$), at most one edge is missing, so every vertex has a triangle among its neighbors and all 5 vertices are good (`five_good_of_card_five`).
- Graphs with $e > 2|W| - 1$ reduce to $e = 2|W| - 1$ by deleting edges via `isGoodVertex_of_le`.
- Graphs that fail to be 3-connected decompose across a minimum cut (`0`, `1`, or `2`-cut) in `good_of_not_three_conn`, combining induction hypotheses on the sides using edge-replacement lifting (`isGoodVertex_replace_edge`).

### 2.3 Watkins–Mesner (1967) Wheel Decomposition (`Erdos916Proofs/WatkinsMesner.lean`)

If a 3-connected graph $G$ has a degree-3 vertex $z$ with $N_G(z) = \{a_1, a_2, a_3\}$ that is **not** good, then no cycle in $G - z$ passes through all three vertices $a_1, a_2, a_3$ (otherwise adding $z$ witnesses `IsGoodVertex G z`). Because $G$ is 3-connected, $G - z$ is 2-connected. Our self-contained formalization of the **Watkins–Mesner (1967) theorem** (`watkins_mesner`) decomposes $G - z$ into two disjoint 2-connected-or-singleton ends $B_1, B_2$ joined by three branch interiors $K_1, K_2, K_3$ containing $a_1, a_2, a_3$ respectively (`WMDecompG`), with endpoints $u_i \in B_1$ and $w_i \in B_2$.

### 2.4 Subcase A: Not All Degree-3 Vertices Are Good (`subcase_not_good`)

For $e(G) \in \{2|V| - 2, 2|V| - 1\}$, `WMDecompG` splits by the shapes of $B_1, B_2$ (up to `WMDecompG.swap`):

- **Type I** (`subcase_type1`, $|B_1| = |B_2| = 1$): Single-vertex ends $u_1 = u_2 = u_3$ and $w_1 = w_2 = w_3$; edge-deficit bookkeeping over the three branches yields $|\mathrm{goodSet}(G)| \ge 5$.
- **Type II** (`subcase_type2`, $|B_1| \ge 3$, $|B_2| = 1$): Tracks the four integer deficits $d_0$ (for $S_0 = B_1^* \cup \{w_1\}$) and $d_1, d_2, d_3$ (for branches $F_i = K_i \cup \{u_i, w_1\}$) together with $s = |N_G(w_1) \cap \{u_1, u_2, u_3\}|$. Extracted standalone dispatch lemmas (`t2_di_neg`, `t2_pair_s0_00`, `t2_dispatch`) cover every deficit combination to yield $|\mathrm{goodSet}(G)| \ge 5$.
- **Type III** (`subcase_type3`, $|B_1| \ge 3$, $|B_2| \ge 3$): Both ends are 2-connected; combining end and branch bounds yields $|\mathrm{goodSet}(G)| \ge 5$.

Notice that `subcase_not_good`, `subcase_type1..3`, and `good_of_not_three_conn` accept `hlt : Fintype.card V ≤ n` because every recursive call lands on a strictly smaller subgraph (`< Fintype.card V`). This cleanly breaks any circularity when proving `P_dense` at size $n - 1$ from `IndHypFull (n - 1)`.

### 2.5 Subcase B: All Degree-3 Vertices Are Good

- **`P_dense`** ($|W| \ge 6$, $e = 2|W| - 1$, 3-connected): By the handshaking lemma, $\sum \deg = 4|W| - 2 < 4|W|$, so some vertex $z$ has degree 3. If $z$ is not good, `subcase_not_good` gives 5 good vertices; if $z$ is good, $G - z$ has $|W| - 1 \ge 5$ vertices and $2(|W| - 1) - 2$ edges, so `P1` gives 4 good vertices in $V \setminus \{z\}$ plus $z$ itself = 5.
- **`P1`** ($e = 2|W| - 2$, 3-connected): The handshaking lemma gives $|D_3| \ge 4$ (`hD3_ge4`), where $D_3 = \{v : \deg(v) = 3\}$. If all of $D_3$ are good, $|\mathrm{goodSet}| \ge 4$; otherwise `subcase_not_good` gives 5.
- **`P1_indep`** (`five_good_of_adj_deg3`): If all of $D_3$ are good and $\mathrm{goodSet} = D_3$ has size 4 with an edge $v_1 v_2 \in E(G[D_3])$, let $N_G(v_1) = \{v_2, b, c\}$ with $\neg G.\mathrm{Adj}(v_2, b)$ (by 3-connectivity) and form $H = (G - v_1) + v_2 b$.
  - If $\deg_G(c) = 3$, deleting $c$ from $H$ yields 2 good vertices outside $\{v_2, b\}$, giving $2 + |\{v_1, v_2, c\}| = 5$.
  - If $H$ is 3-connected, `P1_indep` on $H$ gives 3 good vertices outside $\{v_2, b\}$, giving $3 + |\{v_1, v_2\}| = 5$.
  - Otherwise $H$ is 2-connected with a 2-cut $\{p, q\}$ separating $A$ (meeting $\{v_2, b\}$) from $B$ (containing $c$):
    1. If $e(H[Y]) \ge 2|Y| - 2$, `goodSet(H[Y]) ⊆ goodSet(G) ∩ Y` gives $4 + |\{v_1\}| = 5$.
    2. If $e(H[X]) \ge 2|X| - 1$, `P_dense` on $H[X]$ gives $3$ outside $\{v_2, b\}$ plus $\{v_1, v_2\} = 5$.
    3. If $e(H[X]) = 2|X| - 2$, `P1` gives 2 in $X \setminus \{v_2, b\}$ plus $\{v_1, v_2\} = 4$, and a degree sum on $B$ (with $k_B \ge 2$ boundary edges to $\{p, q\}$ by 3-connectivity of $G$) yields a degree-3 vertex $y \in B$, giving $4 + 1 = 5$.
    4. If $e(H[X]) < 2|X| - 2$, then $pq \notin E(H)$ and both $X^+, Y^+$ are tight ($2m - 2$ edges); lifting $Y^+$ yields 2 good vertices in $B$ plus $\{v_1, v_2\} = 4$, and either $\deg_G(b) = 3$ or `not_subset_four_of_pair_edges` on $X^+$ yields a 5th good vertex outside $B \cup \{v_1, v_2\}$.
- **`P2`**: For $\deg_H(z) = 3$ with $N_H(z) = \{a, b, c\}$, if $\{a, b, c\}$ is a triangle then `exists_deg_eq_three_outside_K4` yields a degree-3 vertex outside $\{z, a, b, c\}$; otherwise deleting $z$ and adding a missing edge $pq$ among $\{a, b, c\}$ yields 4 good vertices in $H - z + pq$, hence at least 1 outside $\{p, q, r\}$, which lifts to $H$ via `good_addEdge_diff_subset`.

---

## 3. Verification Receipts

| Check | Result |
| :--- | :--- |
| `LEAN_NUM_THREADS=2 lake build Challenge Solution Audit` | **PASS** — exit `0` (`6,428` jobs; zero warnings across `Erdos916Proofs/`, `Solution.lean`, and `Audit.lean`). |
| `Audit.lean` (`collectAxioms` + prefix check) | **PASS** — `Erdos916.erdos_916 axioms: [propext, Classical.choice, Quot.sound]`; exact `namespace Erdos916` prefix match against `Challenge.lean`. |
| `LEAN_NUM_THREADS=2 lake env leanchecker --fresh Solution` | **PASS** — exit `0` (clean full transitive kernel replay). |
| `python3 scripts/check-lean-sources.py` | **PASS** — exit `0` (all Lean files valid UTF-8, `module` header present, all `< 10,000` lines). |
| `ruby scripts/validate-formalization.rb formalization.yaml` | **PASS** — exit `0` (`formalization.yaml contains no TEMPLATE values`). |
| `grep` hygiene (`sorry`, `native_decide`, `axiom `, `admit`) in `Erdos916Proofs/`, `Solution.lean`, `Audit.lean` | **PASS** — `0` proof occurrences (only docstring/comment text and the error-message string in `Audit.lean`). |
| `scrub_check.py scan` | **PASS** — exit `0` (`0 secret, PII, LAN, or OS-path leaks detected`). |

*Note on warnings:* Every module in `Erdos916Proofs/`, `Erdos916Proofs.lean`, `Solution.lean`, and `Audit.lean` compiles with zero warnings and zero linter hints; `Challenge.lean` emits only the single expected `declaration uses sorry` warning.
