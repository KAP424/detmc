import Detmc.UVJGramUpper

/-!
# Original CAR targets in the two-layer occupation tensor basis

The first layer is the low base-four digit. We compare only the six already
available literal targets with small rational Kronecker expressions, and cast
these expressions to the old complex Fock operators. No CAR products are
re-evaluated. The final two CAR-facing lemmas reuse `tgtL_eq_tgtQ` indirectly
and inherit its original compiler-trust dependency.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace DQMC.UVJGram

theorem ketStateEquiv_digits (i : Fin 16) :
    (ketStateEquiv i).1.val = i.val % 4 ∧ (ketStateEquiv i).2.val = i.val / 4 := by
  exact ⟨rfl, rfl⟩

private def ns : RMat 4 := diagonal ![0,1,1,2]
private def ds : RMat 4 := diagonal ![0,0,0,1]

/-- Twice each local spin, with the imaginary unit removed from the y axis. -/
private def ps : Fin 3 → RMat 4
  | 0 => !![0,0,0,0; 0,0,1,0; 0,1,0,0; 0,0,0,0]
  | 1 => !![0,0,0,0; 0,0,-1,0; 0,1,0,0; 0,0,0,0]
  | 2 => !![0,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,0]

private def exchangeR (k : Fin 3) : Matrix Fock.State Fock.State ℚ :=
  (if k = 1 then (-1/4 : ℚ) else 1/4) • (ps k ⊗ₖ ps k)

private def targetR : Fin 6 → Matrix Fock.State Fock.State ℚ
  | 0 => ns ⊗ₖ (1 : RMat 4) + (1 : RMat 4) ⊗ₖ ns
  | 1 => ds ⊗ₖ (1 : RMat 4) + (1 : RMat 4) ⊗ₖ ds
  | 2 => ns ⊗ₖ ns
  | 3 => exchangeR 0
  | 4 => exchangeR 1
  | 5 => exchangeR 2

private def literalOK (b : Fin 6) : Prop := ∀ i j : Fin 16,
  (tgtL b).1 i j = targetR b (ketStateEquiv i) (ketStateEquiv j) ∧ (tgtL b).2 i j = 0

private instance (b : Fin 6) : Decidable (literalOK b) :=
  @Nat.decidableForallFin 16 _ fun _ => @Nat.decidableForallFin 16 _ fun _ => inferInstance

set_option maxHeartbeats 2500000 in
-- Six fixed 16-by-16 comparisons over rationals, evaluated by the kernel.
private theorem literal_entries (b : Fin 6) : literalOK b := by
  fin_cases b <;> decide +kernel

private def complexify {ι : Type} (A : Matrix ι ι ℚ) : Matrix ι ι ℂ :=
  A.map (fun q => (q : ℂ))

private theorem literal_cast (b : Fin 6) : tgtF b = complexify (targetR b) := by
  ext i j
  obtain ⟨hr, hi⟩ := literal_entries b (ketStateEquiv.symm i) (ketStateEquiv.symm j)
  simp only [tgtF, toFock_apply, ofQFin, Matrix.of_apply, complexify, Matrix.map_apply,
    hr, hi, Equiv.apply_symm_apply, Rat.cast_zero, zero_mul, add_zero]

private theorem complexify_add {ι : Type} (A B : Matrix ι ι ℚ) :
    complexify (A + B) = complexify A + complexify B := by
  ext i j; simp [complexify]

private theorem complexify_smul {ι : Type} (a : ℚ) (A : Matrix ι ι ℚ) :
    complexify (a • A) = (a : ℂ) • complexify A := by
  ext i j; simp [complexify]

private theorem complexify_kron (A B : RMat 4) :
    complexify (A ⊗ₖ B) = complexify A ⊗ₖ complexify B := by
  ext i j; simp [complexify]

private theorem complexify_one : complexify (1 : RMat 4) = 1 := by
  ext i j; by_cases h : i = j <;> simp [complexify, Matrix.one_apply, h]

private theorem complexify_ns : complexify ns = Fock.number := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [complexify, ns, Fock.number, Matrix.diagonal_apply]

private theorem complexify_ds : complexify ds = Fock.doublon := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [complexify, ds, Fock.doublon, Matrix.diagonal_apply]

private def spinFactor (k : Fin 3) : ℂ := if k = 1 then Complex.I / 2 else 1 / 2

private theorem spinFactor_mul (k : Fin 3) :
    spinFactor k * spinFactor k = ((if k = 1 then -1/4 else 1/4 : ℚ) : ℂ) := by
  by_cases h : k = 1 <;> norm_num [spinFactor, h, div_mul_div_comm, Complex.I_mul_I]

private theorem spin_cast (k : Fin 3) :
    Fock.spin k = spinFactor k • complexify (ps k) := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spinFactor, complexify, ps, Fock.spin, Rung.pauli, Rung.X, Rung.Z] <;> ring

private theorem complexify_exchange (k : Fin 3) :
    complexify (exchangeR k) = Fock.left k * Fock.right k := by
  rw [exchangeR, complexify_smul, complexify_kron, Fock.left, Fock.right,
    ← mul_kronecker_mul, mul_one, one_mul, spin_cast, smul_kronecker, kronecker_smul,
    smul_smul, spinFactor_mul]

/-- Literal target zero in the original tensor-product Fock convention. -/
theorem tgtF_zero_eq_total_number : tgtF 0 = Fock.total Fock.number := by
  rw [literal_cast, targetR, complexify_add, complexify_kron, complexify_kron,
    complexify_ns, complexify_one, Fock.total]

/-- No offset of `U`, `V` or the spin coefficients in the literal target. -/
theorem interactionModel_eq_UVJ (U V : ℝ) (J : Fin 3 → ℝ) :
    interactionModel U V J = UVJ.interaction U V J := by
  simp only [interactionModel, literal_cast, targetR, complexify_add, complexify_kron,
    complexify_one, complexify_ns, complexify_ds, complexify_exchange, UVJ.interaction,
    Fock.total, UVJ.densityProduct, Fin.sum_univ_three, add_assoc]

/-- Number-shift bridge from the four-mode CAR definition. -/
theorem tgtFQ_zero_eq_total_number : tgtFQ 0 = Fock.total Fock.number := by
  rw [tgtFQ_eq_tgtF, tgtF_zero_eq_total_number]

/-- The original CAR target is exactly the original unshifted UVJ interaction. -/
theorem interactionModelQ_eq_UVJ (U V : ℝ) (J : Fin 3 → ℝ) :
    interactionModelQ U V J = UVJ.interaction U V J := by
  rw [interactionModelQ_eq_interactionModel, interactionModel_eq_UVJ]

end DQMC.UVJGram
