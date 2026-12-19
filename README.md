# Erdős Problem #916: Thomassen's Special $K_4$-Subdivision Theorem

Unconditional **Lean 4.36.0** stock-Mathlib formalization of **Erdős Problem #916** (Carsten Thomassen, *"A minimal condition implying a special $K_4$-subdivision in a graph"*, *Archiv der Mathematik* 25 (1974), 210–215), matching `FormalConjectures/ErdosProblems/916.lean` in `google-deepmind/formal-conjectures` token-for-token on `namespace Erdos916` and `theorem erdos_916`.

- **Author:** Tyler Wildberger
- **License:** Apache-2.0
- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Mathlib pin:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms:** `[propext, Classical.choice, Quot.sound]` (`0` `sorry`, `0` custom axioms, `0` `native_decide` in `Erdos916Proofs/`, `Solution.lean`, and `Audit.lean`)

## Theorem Statement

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

Every finite simple graph on $n \ge 2$ vertices with $2n - 2$ edges contains a cycle $c$ and a vertex $v$ outside $c.\mathrm{support}$ adjacent to at least three distinct vertices on $c.\mathrm{support}$ (with $n = 2, 3$ vacuous since $\binom{n}{2} < 2n - 2$).

## Architecture

The proof is organized as a modular 12-file Lean library (`16,238` lines total):

| File | Lines | Contents |
| :--- | ---: | :--- |
| `Challenge.lean` | 56 | Frozen stock-Mathlib challenge statement mirroring `FormalConjectures/ErdosProblems/916.lean` (expected single `sorry`). |
| `Solution.lean` | 56 | Verbatim statement proved by `exact Erdos916Proofs.erdos_916_proof`. |
| `Audit.lean` | 52 | Compile-time `collectAxioms` check and verbatim `namespace Erdos916` declaration-prefix verification. |
| `Erdos916Proofs.lean` | 7 | Root module importing `Erdos916Proofs.FinalTheorem`. |
| `Erdos916Proofs/Basic.lean` | 947 | `IsGoodVertex`, `goodSet`, edge/induced-subgraph counting (`edgesIn`, `addEdge`, `addApex`), triangle criterion, $K_4$ base case, and edge-replacement lifting (`isGoodVertex_replace_edge`). |
| `Erdos916Proofs/Connectivity.lean` | 1,321 | 2-connectivity and 3-connectivity foundations, vertex cuts (`0`, `1`, `2`-cuts), side-path extraction, and Menger-style path lemmas. |
| `Erdos916Proofs/WatkinsMesner.lean` | 2,736 | Self-contained unconditional proof of the **Watkins–Mesner (1967)** three-vertex cycle obstruction theorem (`watkins_mesner`, *Canad. J. Math.* 19, 1319–1328). |
| `Erdos916Proofs/LiftLemmas.lean` | 939 | Degree-3 neighbor extraction, $K_4$ outside-vertex existence, $n = 5$ exactness (`card_goodSet_eq_five_of_card_eq_five`), and lifting helpers. |
| `Erdos916Proofs/BranchLemmas.lean` | 1,926 | Strong-induction bundle `IndHyp`, wheel decomposition `WMDecompG` (`wm_decomp_of_not_good`), and apex/non-adjacent branch-deficit lemmas (`good_of_addApex_d0`, `two_good_in_K_of_d0_nonadj`, `exists_good_in_K_of_d1_nonadj`). |
| `Erdos916Proofs/MainProof.lean` | 2,995 | Extended induction hypothesis `IndHypFull` (adding `P_dense`), non-3-connected reduction (`good_of_not_three_conn`), Type II edge balance (`branch_edge_count_type2`), cyclic rotation `WMDecompG.rot`, and Type I (`subcase_type1`). |
| `Erdos916Proofs/MainTheorem.lean` | 2,862 | Type III (`subcase_type3`) and Type II (`subcase_type2`) wheel-decomposition analyses, decomposed into standalone top-level deficit-dispatch helpers (`t2_di_neg`, `t2_pair_s0_00`, `t2_dispatch`). |
| `Erdos916Proofs/FinalTheorem.lean` | 2,341 | Subcase A dispatcher (`subcase_not_good`), 2-cut splitting (`split_2cut`), dense $n = 5$ (`five_good_of_card_five`), adjacent degree-3 closure (`five_good_of_adj_deg3` via `not_subset_four_of_pair_edges`), strong induction `thomassen_ind`, and `erdos_916_proof`. |

## Reproducible Verification

```bash
lake exe cache get
lake build Challenge Solution Audit
lake env leanchecker --fresh Solution
ruby scripts/validate-formalization.rb formalization.yaml
python3 scripts/check-lean-sources.py
bash ./scripts/verify-comparator.sh   # Linux with bubblewrap (bwrap)
```

## Files & Metadata

- `comparator.json` — statement-comparison metadata for `Erdos916.erdos_916`.
- `formalization.yaml` — Palomar v0.4 metadata manifest.
- `PUBLIC_EXPOSITION_AND_SPECIFICATION_AUDIT.md` — proof exposition, statement fidelity, and axiom/hygiene audit.
- `.github/workflows/ci.yml` — Palomar v0.4 CI workflow (`lean`, `leanchecker`, `nanoda_bin`, `con-ron`).

## Acknowledgements

Mathematical credit belongs to Paul Erdős (1967), Gabriel Dirac (1960), Mark E. Watkins & Dale M. Mesner (1967), and Carsten Thomassen (1974). Thanks to Google DeepMind's Formal Conjectures authors for `FormalConjectures/ErdosProblems/916.lean` and the Mathlib community.
