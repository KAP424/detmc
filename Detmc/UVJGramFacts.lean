import Detmc.UVJGramLiterals
import Detmc.UVJGramData
import Detmc.UVJGramTableDefs
open DQMC.UVJGram
open Matrix
open scoped BigOperators
noncomputable section
namespace DQMC.UVJGram

set_option maxHeartbeats 4000000
set_option trustEvalAsAxioms true

/-! ## Bilinearity of `innerQ` -/

lemma innerQ_add_left {n} (A B C : CMat n) :
    innerQ (A + B) C = innerQ A C + innerQ B C := by
  simp [innerQ, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  ring_nf

lemma innerQ_smul_left {n} (q : Rat) (A C : CMat n) :
    innerQ (cmatScale q A) C = q * innerQ A C := by
  simp [innerQ, cmatScale, Matrix.of_apply, mul_add, mul_assoc, Finset.mul_sum,
    Finset.sum_add_distrib]

lemma innerQ_zero_left {n} (C : CMat n) : innerQ (0 : CMat n) C = 0 := by
  simp [innerQ]

lemma innerQ_sum_left {ι : Type*} [Fintype ι] {n} (A : ι → CMat n) (C : CMat n) :
    innerQ (∑ i, A i) C = ∑ i, innerQ (A i) C := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) ?_ ?_
  · simp [innerQ]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, innerQ_add_left, ih]

/-- The literal representatives of the 16 test operators, as linear combinations
of the six literal target operators. -/
def testMat (f : Fin 16) : CMat 16 :=
  ∑ b : Fin 6, cmatScale (coeffM f b) (tgtL b)

/-! ## Scalar tables (checked by `norm_num`) -/

theorem facetM_eq_sum (f : Fin 16) (b : Fin 6) :
    facetM f b = ∑ a : Fin 6, coeffM f a * gramM a b := by
  fin_cases f <;> fin_cases b <;>
    norm_num [facetM, coeffM, gramM, Fin.sum_univ_succ, Fin.sum_univ_zero]

theorem wPM_eq_sum (f : Fin 16) (i : Fin 6) :
    wPM f i = ∑ b : Fin 6, coeffM f b * tgtDiagP b i := by
  fin_cases f <;> fin_cases i <;>
    norm_num [wPM, coeffM, tgtDiagP, Fin.sum_univ_succ, Fin.sum_univ_zero]

theorem wMM_eq_sum (f : Fin 16) (j : Fin 10) :
    wMM f j = ∑ b : Fin 6, coeffM f b * tgtDiagM b j := by
  fin_cases f <;> fin_cases j <;>
    norm_num [wMM, coeffM, tgtDiagM, Fin.sum_univ_succ, Fin.sum_univ_zero]

theorem wPM_nonneg (f : Fin 16) (i : Fin 6) : 0 ≤ wPM f i := by
  fin_cases f <;> fin_cases i <;> norm_num [wPM]

theorem wMM_nonneg (f : Fin 16) (j : Fin 10) : 0 ≤ wMM f j := by
  fin_cases f <;> fin_cases j <;> norm_num [wMM]

/-! ## Literal matrix tables (compiled by `native_decide`) -/

instance decGramL : Decidable (∀ a : Fin 6, ∀ b : Fin 6,
    innerQ (tgtL a) (tgtL b) = gramM a b) :=
  @Nat.decidableForallFin 6
    (fun a => ∀ b : Fin 6, innerQ (tgtL a) (tgtL b) = gramM a b)
    (fun a => @Nat.decidableForallFin 6
      (fun b => innerQ (tgtL a) (tgtL b) = gramM a b)
      (fun b => instDecidableEqRat (innerQ (tgtL a) (tgtL b)) (gramM a b)))

theorem gramL_eq : ∀ a : Fin 6, ∀ b : Fin 6,
    innerQ (tgtL a) (tgtL b) = gramM a b := by
  native_decide

instance decDiagPL : Decidable (∀ b : Fin 6, ∀ i : Fin 6,
    innerQ (tgtL b) (diagPL i) = tgtDiagP b i) :=
  @Nat.decidableForallFin 6
    (fun b => ∀ i : Fin 6, innerQ (tgtL b) (diagPL i) = tgtDiagP b i)
    (fun b => @Nat.decidableForallFin 6
      (fun i => innerQ (tgtL b) (diagPL i) = tgtDiagP b i)
      (fun i => instDecidableEqRat (innerQ (tgtL b) (diagPL i)) (tgtDiagP b i)))

theorem tgtDiagP_eq : ∀ b : Fin 6, ∀ i : Fin 6,
    innerQ (tgtL b) (diagPL i) = tgtDiagP b i := by
  native_decide

instance decDiagML : Decidable (∀ b : Fin 6, ∀ j : Fin 10,
    innerQ (tgtL b) (diagML j) = tgtDiagM b j) :=
  @Nat.decidableForallFin 6
    (fun b => ∀ j : Fin 10, innerQ (tgtL b) (diagML j) = tgtDiagM b j)
    (fun b => @Nat.decidableForallFin 10
      (fun j => innerQ (tgtL b) (diagML j) = tgtDiagM b j)
      (fun j => instDecidableEqRat (innerQ (tgtL b) (diagML j)) (tgtDiagM b j)))

theorem tgtDiagM_eq : ∀ b : Fin 6, ∀ j : Fin 10,
    innerQ (tgtL b) (diagML j) = tgtDiagM b j := by
  native_decide

instance decPairP0 : Decidable (∀ b : Fin 6, ∀ i : Fin 6, ∀ j : Fin 6,
    innerQ (tgtL b) (pairP0 i j) = 0) :=
  @Nat.decidableForallFin 6
    (fun b => ∀ i : Fin 6, ∀ j : Fin 6, innerQ (tgtL b) (pairP0 i j) = 0)
    (fun b => @Nat.decidableForallFin 6
      (fun i => ∀ j : Fin 6, innerQ (tgtL b) (pairP0 i j) = 0)
      (fun i => @Nat.decidableForallFin 6
        (fun j => innerQ (tgtL b) (pairP0 i j) = 0)
        (fun j => instDecidableEqRat (innerQ (tgtL b) (pairP0 i j)) 0)))

theorem pairP0_zero : ∀ b : Fin 6, ∀ i : Fin 6, ∀ j : Fin 6,
    innerQ (tgtL b) (pairP0 i j) = 0 := by
  native_decide

instance decPairM0 : Decidable (∀ b : Fin 6, ∀ i : Fin 10, ∀ j : Fin 10,
    innerQ (tgtL b) (pairM0 i j) = 0) :=
  @Nat.decidableForallFin 6
    (fun b => ∀ i : Fin 10, ∀ j : Fin 10, innerQ (tgtL b) (pairM0 i j) = 0)
    (fun b => @Nat.decidableForallFin 10
      (fun i => ∀ j : Fin 10, innerQ (tgtL b) (pairM0 i j) = 0)
      (fun i => @Nat.decidableForallFin 10
        (fun j => innerQ (tgtL b) (pairM0 i j) = 0)
        (fun j => instDecidableEqRat (innerQ (tgtL b) (pairM0 i j)) 0)))

theorem pairM0_zero : ∀ b : Fin 6, ∀ i : Fin 10, ∀ j : Fin 10,
    innerQ (tgtL b) (pairM0 i j) = 0 := by
  native_decide

/-! ## Consequences for the 16 literal test operators -/

lemma testMat_target (f : Fin 16) (b : Fin 6) :
    innerQ (testMat f) (tgtL b) = facetM f b := by
  rw [testMat, innerQ_sum_left]
  simp only [innerQ_smul_left]
  rw [facetM_eq_sum f b]
  apply Finset.sum_congr rfl
  intro a _
  rw [gramL_eq a b]

lemma testMat_diagP (f : Fin 16) (i : Fin 6) :
    innerQ (testMat f) (diagPL i) = wPM f i := by
  rw [testMat, innerQ_sum_left]
  simp only [innerQ_smul_left]
  rw [wPM_eq_sum f i]
  apply Finset.sum_congr rfl
  intro a _
  rw [tgtDiagP_eq a i]

lemma testMat_diagM (f : Fin 16) (j : Fin 10) :
    innerQ (testMat f) (diagML j) = wMM f j := by
  rw [testMat, innerQ_sum_left]
  simp only [innerQ_smul_left]
  rw [wMM_eq_sum f j]
  apply Finset.sum_congr rfl
  intro a _
  rw [tgtDiagM_eq a j]

lemma testMat_pairP0 (f : Fin 16) (i j : Fin 6) :
    innerQ (testMat f) (pairP0 i j) = 0 := by
  rw [testMat, innerQ_sum_left]
  simp only [innerQ_smul_left]
  apply Finset.sum_eq_zero
  intro a _
  rw [pairP0_zero a i j, mul_zero]

lemma testMat_pairM0 (f : Fin 16) (i j : Fin 10) :
    innerQ (testMat f) (pairM0 i j) = 0 := by
  rw [testMat, innerQ_sum_left]
  simp only [innerQ_smul_left]
  apply Finset.sum_eq_zero
  intro a _
  rw [pairM0_zero a i j, mul_zero]

end DQMC.UVJGram
