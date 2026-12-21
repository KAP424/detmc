import Detmc.UVJGramFacts

/-!
# Target-table bridge to the original Fock definitions

The six literal target tables used in the class-0 upper-bound proof are
checked here against the Fock/CAR definitions `tgtQ` in `UVJGramDefs`.
The check uses `native_decide`, so the theorem name below appears in the
axiom audit with its own native-decide trust axiom.
-/

open DQMC.UVJGram
open scoped BigOperators
noncomputable section
namespace DQMC.UVJGram

set_option trustEvalAsAxioms true

instance decTgtL_eq_tgtQ : Decidable (∀ b : Fin 6, tgtL b = tgtQ b) :=
  @Nat.decidableForallFin 6 (fun b => tgtL b = tgtQ b) (fun b => inferInstance)

theorem tgtL_eq_tgtQ : ∀ b : Fin 6, tgtL b = tgtQ b := by
  native_decide

lemma testMat_eq_testQ (f : Fin 16) : testMat f = testQ f := by
  simp [testMat, testQ, tgtL_eq_tgtQ]

end DQMC.UVJGram
