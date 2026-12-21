import Mathlib

/-!
# Gaussian parameter integrals for Hermitian matrices

For a Hermitian matrix `H` over `ℂ` and any `z : ℂ`,

`∫ x, exp ((z * x) • H) i j ∂gaussianReal 0 1 = exp ((z ^ 2 / 2) • H ^ 2) i j`.

The proof diagonalizes `H` by a unitary matrix (the spectral theorem), computes the
exponential entrywise on the diagonal matrix, and integrates term by term using the
complex moment generating function of the standard Gaussian.
-/

open Matrix Complex MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.Operator

noncomputable section

namespace DQMC.Gaussian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation of the matrix exponential by a unitary matrix. -/
private lemma exp_unitary_conj (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    NormedSpace.exp ((U : Matrix n n ℂ) * A * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * NormedSpace.exp A * star (U : Matrix n n ℂ) := by
  let u : (Matrix n n ℂ)ˣ := Unitary.toUnits U
  have hu : ((u : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = (U : Matrix n n ℂ) := rfl
  have hui : (((u⁻¹ : (Matrix n n ℂ)ˣ) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      star (U : Matrix n n ℂ) := rfl
  have h := Matrix.exp_units_conj u A
  rw [hu, hui] at h
  exact h

/-- Entry formula for `U * diagonal w * star U`. -/
private lemma mul_diagonal_mul_apply (U : Matrix n n ℂ) (w : n → ℂ) (i j : n) :
    (U * diagonal w * star U) i j = ∑ a, U i a * w a * star U a j := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- Exponential of a scalar multiple of a diagonal matrix. -/
private lemma exp_smul_diagonal (v : n → ℂ) (c : ℂ) :
    NormedSpace.exp (c • diagonal v) = diagonal (fun a => Complex.exp (c * v a)) := by
  have hsm : c • diagonal v = diagonal (fun a => c * v a) := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [hsm, Matrix.exp_diagonal]
  congr 1
  funext a
  rw [Pi.coe_exp]
  exact congrFun Complex.exp_eq_exp_ℂ.symm (c * v a)

/-- Integrability of `x ↦ cexp (w * x)` against the standard Gaussian. -/
private lemma integrable_cexp_gaussian (w : ℂ) :
    Integrable (fun x : ℝ => cexp (w * (x : ℂ))) (gaussianReal 0 1) := by
  have h := ProbabilityTheory.integrable_cexp_mul_of_re_mem_integrableExpSet
    (X := id) (μ := gaussianReal 0 1) (z := w) (by fun_prop) ?_
  · simpa using h
  · rw [ProbabilityTheory.integrableExpSet_id_gaussianReal]
    trivial

/-- Complex moment generating function of the standard Gaussian. -/
private lemma integral_cexp_gaussian (w : ℂ) :
    (∫ x : ℝ, cexp (w * (x : ℂ)) ∂gaussianReal 0 1) = cexp (w ^ 2 / 2) := by
  have h := ProbabilityTheory.complexMGF_id_gaussianReal (μ := 0) (v := 1) (z := w)
  rw [ProbabilityTheory.complexMGF] at h
  simpa using h

/-- Gaussian integral of the exponential of a finite-dimensional Hermitian matrix. -/
theorem hs {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hh : H.IsHermitian)
    (z : ℂ) (i j : n) :
    (∫ x : ℝ, NormedSpace.exp ((z * (x : ℂ)) • H) i j
        ∂ProbabilityTheory.gaussianReal 0 1) =
      NormedSpace.exp ((z ^ 2 / 2) • (H ^ 2)) i j := by
  classical
  let U : Matrix.unitaryGroup n ℂ := hh.eigenvectorUnitary
  let v : n → ℂ := fun a => (hh.eigenvalues a : ℂ)
  let D : Matrix n n ℂ := diagonal v
  have h1 : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have h2 : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self U
  -- Spectral decomposition
  have hH : H = (U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ) := by
    rw [hh.spectral_theorem]
    simp [U, D, v, Unitary.conjStarAlgAut_apply, Function.comp_def]
  -- Scalar multiple of the decomposition
  have hsmul : ∀ x : ℝ, (z * (x : ℂ)) • H =
      (U : Matrix n n ℂ) * ((z * (x : ℂ)) • D) * star (U : Matrix n n ℂ) := by
    intro x
    rw [hH]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  -- Exponentiated decomposition, entrywise
  have hentry : ∀ x : ℝ, NormedSpace.exp ((z * (x : ℂ)) • H) i j =
      ∑ a, (U : Matrix n n ℂ) i a * star (U : Matrix n n ℂ) a j *
        cexp ((z * v a) * (x : ℂ)) := by
    intro x
    rw [hsmul x, exp_unitary_conj U, exp_smul_diagonal v]
    rw [mul_diagonal_mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    have harg : (z * (x : ℂ)) * v a = (z * v a) * (x : ℂ) := by ring
    rw [harg]
    ring
  -- Term-by-term integration
  have hint : ∀ a : n, Integrable (fun x : ℝ =>
      (U : Matrix n n ℂ) i a * star (U : Matrix n n ℂ) a j *
        cexp ((z * v a) * (x : ℂ))) (gaussianReal 0 1) := by
    intro a
    exact (integrable_cexp_gaussian (z * v a)).const_mul _
  have hInt : (∫ x : ℝ, NormedSpace.exp ((z * (x : ℂ)) • H) i j
        ∂ProbabilityTheory.gaussianReal 0 1) =
      ∑ a, (U : Matrix n n ℂ) i a * star (U : Matrix n n ℂ) a j *
        cexp ((z ^ 2 / 2) * (v a) ^ 2) := by
    calc
      (∫ x : ℝ, NormedSpace.exp ((z * (x : ℂ)) • H) i j ∂ProbabilityTheory.gaussianReal 0 1)
          = ∫ x : ℝ, (∑ a, (U : Matrix n n ℂ) i a * star (U : Matrix n n ℂ) a j *
              cexp ((z * v a) * (x : ℂ))) ∂ProbabilityTheory.gaussianReal 0 1 := by
            simp_rw [hentry]
      _ = ∑ a, ∫ x : ℝ, (U : Matrix n n ℂ) i a * star (U : Matrix n n ℂ) a j *
              cexp ((z * v a) * (x : ℂ)) ∂ProbabilityTheory.gaussianReal 0 1 := by
            rw [integral_finsetSum _ (fun a _ => hint a)]
      _ = ∑ a, (U : Matrix n n ℂ) i a * star (U : Matrix n n ℂ) a j *
              cexp ((z * v a) ^ 2 / 2) := by
            apply Finset.sum_congr rfl
            intro a _
            rw [integral_const_mul, integral_cexp_gaussian]
      _ = ∑ a, (U : Matrix n n ℂ) i a * star (U : Matrix n n ℂ) a j *
              cexp ((z ^ 2 / 2) * (v a) ^ 2) := by
            apply Finset.sum_congr rfl
            intro a _
            congr 2
            ring
  -- Square of the decomposition
  have hH2 : H ^ 2 = (U : Matrix n n ℂ) * D ^ 2 * star (U : Matrix n n ℂ) := by
    calc H ^ 2 = ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)) *
          ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)) := by rw [hH, pow_two]
      _ = (U : Matrix n n ℂ) * D * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * D *
            star (U : Matrix n n ℂ) := by simp only [mul_assoc]
      _ = (U : Matrix n n ℂ) * D ^ 2 * star (U : Matrix n n ℂ) := by
            rw [h1]
            simp only [mul_assoc, mul_one, pow_two]
  have hsmul2 : (z ^ 2 / 2) • H ^ 2 =
      (U : Matrix n n ℂ) * ((z ^ 2 / 2) • D ^ 2) * star (U : Matrix n n ℂ) := by
    rw [hH2]
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  have hD2 : D ^ 2 = diagonal (fun a => (v a) ^ 2) := by
    change (diagonal v) ^ 2 = _
    rw [pow_two, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    ring
  have hrhs : NormedSpace.exp ((z ^ 2 / 2) • (H ^ 2)) i j =
      ∑ a, (U : Matrix n n ℂ) i a * star (U : Matrix n n ℂ) a j *
        cexp ((z ^ 2 / 2) * (v a) ^ 2) := by
    rw [hsmul2, exp_unitary_conj U, hD2, exp_smul_diagonal]
    rw [mul_diagonal_mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    ring
  exact hInt.trans hrhs.symm

end DQMC.Gaussian

end
