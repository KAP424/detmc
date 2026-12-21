import Detmc.Propagation

/-!
# Regression tests for `Detmc.Kramers` and `Detmc.Propagation`

These tests are self-contained examples; they do not alter the library.

* `R2` is the quaternionic structure `i σ_y = !![0, 1; -1, 0]`.
* `Z2 = diag(iπ, -iπ)` is `R2`-invariant and has `exp Z2 = -1`, so the
  propagator `-I` is allowed and produces the zero weight `det (1 + (-I)) = 0`.
* With `T² = +1` only reality survives: the 1×1 example `U = 1`, `B = -1`
  has real determinant `-1`, which is negative.
* `List.replicate k Z2`, and mixed lists of `R2`-invariant generators, test
  the ordered-product theorem for arbitrary length.
-/

open Matrix DQMC NormedSpace
open scoped Kronecker

noncomputable section

namespace DQMC.Tests

/-- The concrete quaternionic structure `R = i σ_y = !![0, 1; -1, 0]`. -/
def R2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

lemma bar_R2 : bar R2 = R2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bar, R2]

lemma R2_mul_bar_R2 : R2 * bar R2 = -1 := by
  rw [bar_R2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R2, Matrix.mul_apply, Fin.sum_univ_two]

/-- An invariant diagonal generator with `exp Z = -1`. -/
def Z2 : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![Complex.I * (Real.pi : ℂ), -(Complex.I * (Real.pi : ℂ))]

lemma bar_Z2 : bar Z2 = -Z2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bar, Z2]

lemma invariant_R2_Z2 : Invariant R2 Z2 := by
  rw [Invariant, bar_Z2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R2, Z2, Matrix.mul_apply, Fin.sum_univ_two]

lemma invariant_R2_R2 : Invariant R2 R2 := by
  rw [Invariant, bar_R2]

/-- `Z2` is a generator whose propagator is exactly `-I`. -/
lemma exp_Z2 : exp Z2 = -1 := by
  have h1 : Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I := mul_comm _ _
  rw [Z2, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pi.exp_def, h1]
  · rw [← Complex.exp_eq_exp_ℂ]
    exact Complex.exp_pi_mul_I
  · rw [← Complex.exp_eq_exp_ℂ]
    exact Complex.exp_neg_pi_mul_I

/-- The propagator `-I` is `R2`-invariant (it commutes with everything). -/
lemma invariant_R2_neg_one : Invariant R2 (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : bar (-1 : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bar]
  rw [Invariant, h]
  simp

/-- Zero-weight regression: `R = iσ_y`, propagator `-I` gives `det (1 + (-I)) = 0`. -/
theorem weight_Z2 : weight 1 [Z2] = 0 := by
  simp [weight, exp_Z2]

theorem weight_Z2_im_re : (weight 1 [Z2]).im = 0 ∧ 0 ≤ (weight 1 [Z2]).re := by
  rw [weight_Z2]
  norm_num

/-- The general theorem also certifies this zero-weight configuration. -/
example : (weight 1 [Z2]).im = 0 ∧ 0 ≤ (weight 1 [Z2]).re :=
  weight_nonneg R2_mul_bar_R2 (by norm_num : (0 : ℝ) ≤ 1) [Z2] (by
    intro A hA
    simp only [List.mem_singleton] at hA
    rw [hA]
    exact invariant_R2_Z2)

lemma invariant_replicate_Z2 (k : ℕ) :
    ∀ A ∈ List.replicate k Z2, Invariant R2 A := by
  intro A hA
  rw [List.eq_of_mem_replicate hA]
  exact invariant_R2_Z2

/-- Arbitrarily long ordered products of the zero-weight generator. -/
theorem weight_replicate_Z2_nonneg (p : ℝ) (hp : 0 ≤ p) (k : ℕ) :
    (weight p (List.replicate k Z2)).im = 0 ∧
      0 ≤ (weight p (List.replicate k Z2)).re :=
  weight_nonneg R2_mul_bar_R2 hp _ (invariant_replicate_Z2 k)

lemma weight_replicate_Z2_odd {k : ℕ} (hk : Odd k) :
    weight 1 (List.replicate k Z2) = 0 := by
  simp only [weight, List.map_replicate, exp_Z2, List.prod_replicate]
  rw [hk.neg_one_pow]
  norm_num

lemma weight_replicate_Z2_even {k : ℕ} (hk : Even k) :
    weight 1 (List.replicate k Z2) = 4 := by
  simp only [weight, List.map_replicate, exp_Z2, List.prod_replicate]
  rw [hk.neg_one_pow]
  have h2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) + 1 = (2 : ℂ) • 1 := by
    ext i j
    by_cases h : i = j
    · simp [h]; norm_num
    · simp [h]
  rw [h2, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
  norm_num

/-! ## Direct `kramers_det` boundary checks

`kramers_det` must also cover singular propagators: the weight can be zero.
-/

/-- Singular boundary: the zero matrix satisfies both hypotheses. -/
example : (0 : Matrix (Fin 2) (Fin 2) ℂ).det.im = 0 ∧
    0 ≤ (0 : Matrix (Fin 2) (Fin 2) ℂ).det.re :=
  kramers_det 0 R2 R2_mul_bar_R2 (by simp)

/-- Invertible but negative-looking case in even dimension: `B = -1` has det `1 ≥ 0`. -/
example : ((-1 : Matrix (Fin 2) (Fin 2) ℂ).det).im = 0 ∧
    0 ≤ ((-1 : Matrix (Fin 2) (Fin 2) ℂ).det).re :=
  kramers_det (-1) R2 R2_mul_bar_R2 invariant_R2_neg_one

example : ((-1 : Matrix (Fin 2) (Fin 2) ℂ).det) = 1 := by
  simp [Matrix.det_neg]

/-- A genuinely non-diagonal complex example: `B = !![I, 1; -1, -I]`, `det B = 2`. -/
def Bq : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 1; -1, -Complex.I]

lemma invariant_R2_Bq : Invariant R2 Bq := by
  rw [Invariant]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R2, Bq, bar, Matrix.mul_apply, Fin.sum_univ_two]

example : Bq.det = 2 := by
  simp [Bq, Matrix.det_fin_two_of]
  norm_num

example : Bq.det.im = 0 ∧ 0 ≤ Bq.det.re :=
  kramers_det Bq R2 R2_mul_bar_R2 invariant_R2_Bq

/-! ## Ordered products of arbitrary length

`Z2` and `R2` do not commute, yet every ordering of a list of invariant
generators is invariant (the assumption is per-factor, never commutativity).
-/

lemma R2_mul_Z2_anticommute : R2 * Z2 = -(Z2 * R2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [R2, Z2, Matrix.mul_apply, Fin.sum_univ_two]

lemma R2_mul_Z2_ne : R2 * Z2 ≠ Z2 * R2 := by
  intro h
  have h01 : (R2 * Z2) 0 1 = (Z2 * R2) 0 1 := by rw [h]
  rw [R2_mul_Z2_anticommute] at h01
  simp [R2, Z2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hpi : ((Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  exact hpi (by linear_combination (-1 / 2 : ℂ) * h01)

/-- Arbitrary-length ordered product mixing the two noncommuting invariant generators. -/
def mixedList (k : ℕ) : List (Matrix (Fin 2) (Fin 2) ℂ) :=
  List.replicate k Z2 ++ [R2] ++ List.replicate k Z2

lemma mixedList_length (k : ℕ) : (mixedList k).length = 2 * k + 1 := by
  simp [mixedList]; omega

lemma invariant_mixedList (k : ℕ) :
    ∀ A ∈ mixedList k, Invariant R2 A := by
  intro A hA
  simp only [mixedList, List.mem_append, List.mem_replicate, List.mem_singleton] at hA
  rcases hA with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩
  · exact invariant_R2_Z2
  · exact invariant_R2_R2
  · exact invariant_R2_Z2

theorem weight_mixedList_nonneg (p : ℝ) (hp : 0 ≤ p) (k : ℕ) :
    (weight p (mixedList k)).im = 0 ∧ 0 ≤ (weight p (mixedList k)).re :=
  weight_nonneg R2_mul_bar_R2 hp _ (invariant_mixedList k)

/-! ## `T² = +1`: reality without nonnegativity -/

/-- A `T² = +1` intertwiner makes `U` invertible too (its determinant has norm `1`),
and still forces the determinant of `B` to be real. -/
theorem det_im_eq_zero_of_T2_plus_one {m : Type*} [Fintype m] [DecidableEq m]
    (B U : Matrix m m ℂ) (hT2 : U * bar U = 1) (hUB : U * bar B = B * U) :
    B.det.im = 0 := by
  have hU0 : U.det ≠ 0 := by
    intro h0
    have hdet : U.det * (bar U).det = 1 := by
      have h := congrArg Matrix.det hT2
      simpa [Matrix.det_mul] using h
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet
  have h : B.det = star B.det := det_eq_conj_det_of_commute U B hU0 hUB
  have h3 : (star B.det).im = -(B.det).im := by
    have h2' : star B.det = (starRingEnd ℂ) B.det := rfl
    rw [h2', Complex.conj_im]
  have h4 : B.det.im = (star B.det).im := congrArg Complex.im h
  rw [h3] at h4
  linarith

/-- The 1×1 `T² = +1` model: `U = 1`, `B = -1`. -/
abbrev U1 : Matrix Unit Unit ℂ := 1
abbrev B1 : Matrix Unit Unit ℂ := -1

lemma U1_T2_plus_one : U1 * bar U1 = 1 := by
  simp [U1, bar]

lemma U1_intertwines_B1 : U1 * bar B1 = B1 * U1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [U1, B1, bar]

lemma det_B1_eq : B1.det = -1 := by
  simp [B1]

/-- `T² = +1` still gives reality in one dimension... -/
lemma B1_det_im : B1.det.im = 0 :=
  det_im_eq_zero_of_T2_plus_one B1 U1 U1_T2_plus_one U1_intertwines_B1

/-- ...but the real determinant is negative: `T² = +1` cannot replace `T² = -1`. -/
theorem T2_plus_one_negative_counterexample :
    B1.det.im = 0 ∧ B1.det.re = -1 ∧ ¬ 0 ≤ B1.det.re := by
  rw [det_B1_eq]
  norm_num

/-! ## Tensor/lattice lift on a two-site chain -/

/-- Two-site lift: `Q = 1 ⊗ R2` on `Fin 2 × Fin 2`. -/
def Qlat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ R2

lemma Qlat_mul_bar_Qlat : Qlat * bar Qlat = -1 :=
  lattice_square R2_mul_bar_R2

/-- A real spatial hopping matrix. -/
def hop2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

lemma bar_hop2 : bar hop2 = hop2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bar, hop2]

/-- The real spatial hopping tensored with the internal invariant generator is `Qlat`-invariant. -/
lemma invariant_lattice_hopping : Invariant Qlat (hop2 ⊗ₖ Z2) :=
  Invariant.lift invariant_R2_Z2 hop2 bar_hop2

theorem weight_lattice_hopping_nonneg (p : ℝ) (hp : 0 ≤ p) :
    (weight p [hop2 ⊗ₖ Z2]).im = 0 ∧ 0 ≤ (weight p [hop2 ⊗ₖ Z2]).re :=
  weight_nonneg Qlat_mul_bar_Qlat hp _ (by
    intro A hA
    simp only [List.mem_singleton] at hA
    rw [hA]
    exact invariant_lattice_hopping)

end DQMC.Tests
