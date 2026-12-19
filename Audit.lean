/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Block Audit (`Audit.lean`)

Verifies at elaboration time that:
1. `Erdos916.erdos_916` in `Solution.lean` depends strictly on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0` `Lean.ofReduceBool` /
   `native_decide`, and `0` custom axioms).
2. `Challenge.lean` and `Solution.lean` share the exact `namespace Erdos916` theorem statement
   prefix verbatim.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Erdos916.erdos_916
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
    logInfo m!"{thm} axioms: {axioms.toList}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let defMarker := "          ∃ s : Finset V, s.card = 3 ∧ ∀ w ∈ s, w ∈ c.support ∧ G.Adj v w := by"
  let chalTail := (chalSrc.splitOn "\nnamespace Erdos916\n").drop 1
  let solTail := (solSrc.splitOn "\nnamespace Erdos916\n").drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn defMarker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ defMarker)) then
        throwError "Solution.lean theorem statement diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Statement marker missing in Challenge.lean"
  | _, _ => throwError "Expected single `namespace Erdos916` block"

#check Erdos916.erdos_916
