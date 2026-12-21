import Detmc.Kramers

/-!
# From per-generator intertwining to nonnegative DQMC weights

Lists are ordered, leftmost factor first. No simultaneous diagonalization, invertibility
of `1 + B`, or commutativity between different factors is needed.
-/

open Matrix NormedSpace
open scoped Kronecker
noncomputable section

namespace DQMC

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Entrywise complex conjugation, not the adjoint. -/
def bar (A : Matrix n n ℂ) := A.map (fun z => star z)

/-- The generator or propagator A commutes with the anti-linear operator R K. -/
def Invariant (R A : Matrix n n ℂ) : Prop := R * bar A = A * R

variable {R A B : Matrix n n ℂ}

omit [DecidableEq n] in
theorem bar_mul (A B : Matrix n n ℂ) : bar (A * B) = bar A * bar B := by
  exact Matrix.map_mul (f := starRingEnd ℂ)

omit [Fintype n] in
theorem bar_one : bar (1 : Matrix n n ℂ) = 1 :=
  Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _)

theorem Invariant.one (R : Matrix n n ℂ) : Invariant R 1 := by
  rw [Invariant, bar_one, mul_one, one_mul]

omit [DecidableEq n] in
theorem Invariant.mul (ha : Invariant R A) (hb : Invariant R B) : Invariant R (A * B) := by
  unfold Invariant at *
  rw [bar_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]

omit [DecidableEq n] in
theorem Invariant.add (ha : Invariant R A) (hb : Invariant R B) : Invariant R (A + B) := by
  have he : bar (A + B) = bar A + bar B := by ext i j; simp [bar]
  unfold Invariant at *
  rw [he, mul_add, add_mul, ha, hb]

omit [DecidableEq n] in
theorem Invariant.scale (ha : Invariant R A) (r : ℝ) : Invariant R (r • A) := by
  have he : bar (r • A) = r • bar A := by ext i j; simp [bar]
  unfold Invariant at *
  rw [he, mul_smul_comm, smul_mul_assoc, ha]

theorem bar_exp (A : Matrix n n ℂ) : bar (exp A) = exp (bar A) := by
  change (exp A)ᴴᵀ = exp Aᴴᵀ
  rw [Matrix.exp_transpose, Matrix.exp_conjTranspose]

open scoped Matrix.Norms.Operator in
theorem Invariant.exponential (ha : Invariant R A) : Invariant R (exp A) := by
  rw [Invariant, bar_exp]
  exact (show SemiconjBy R (bar A) A from ha).exp_right

theorem Invariant.product (xs : List (Matrix n n ℂ)) (hx : ∀ A ∈ xs, Invariant R A) :
    Invariant R xs.prod := by
  induction xs with
  | nil => exact Invariant.one R
  | cons A xs ih =>
    rw [List.prod_cons]
    exact (hx A (by simp)).mul (ih (fun B hb => hx B (by simp [hb])))

/-- The exact finite-temperature single-particle determinant with a real prefactor. -/
def weight (p : ℝ) (generators : List (Matrix n n ℂ)) : ℂ :=
  p * (1 + (generators.map exp).prod).det

theorem weight_nonneg (hR : R * bar R = -1) {p : ℝ} (hp : 0 ≤ p)
    (xs : List (Matrix n n ℂ)) (hx : ∀ A ∈ xs, Invariant R A) :
    (weight p xs).im = 0 ∧ 0 ≤ (weight p xs).re := by
  have hprod : Invariant R (xs.map exp).prod := by
    apply Invariant.product
    intro A ha
    obtain ⟨B, hb, rfl⟩ := List.mem_map.mp ha
    exact (hx B hb).exponential
  obtain ⟨hi, hr⟩ := kramers_det _ R hR ((Invariant.one R).add hprod)
  simp only [weight, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    hi, mul_zero, add_zero, Complex.mul_re, sub_zero]
  exact ⟨trivial, mul_nonneg hp hr⟩

omit [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] in
theorem bar_kron (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    bar (X ⊗ₖ Y) = bar X ⊗ₖ bar Y := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [bar]

/-- Lift an on-rung symmetry to any finite lattice. -/
theorem lattice_square (hR : R * bar R = -1) :
    let Q := (1 : Matrix m m ℂ) ⊗ₖ R
    Q * bar Q = -1 := by
  dsimp only
  rw [bar_kron, bar_one, ← mul_kronecker_mul, one_mul, hR]
  rw [← neg_one_smul ℂ (1 : Matrix n n ℂ), kronecker_smul, one_kronecker_one, neg_one_smul]

omit [DecidableEq n] in
/-- Real spatial hopping, projectors and field patterns tensor invariant internal matrices. -/
theorem Invariant.lift (ha : Invariant R A) (X : Matrix m m ℂ) (hx : bar X = X) :
    Invariant ((1 : Matrix m m ℂ) ⊗ₖ R) (X ⊗ₖ A) := by
  unfold Invariant at *
  rw [bar_kron, hx, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, ha]

end DQMC
