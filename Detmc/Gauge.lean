import Detmc.Fock

/-!
# Do not count rotated representatives as new interactions

At zero interlayer hopping the second layer admits an independent uniform spin
rotation. On one rung, conjugation by its Fock representative changes J to d*J.
This proves local equivalence, not a classification of all HS transformations.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace DQMC.Fock

/-- Exterior action of each Pauli matrix: 1 on vacuum and det σ = -1 on the pair. -/
def rotation : Fin 4 → Local :=
  ![1, 1 - number + (2 : ℂ) • spin 0, 1 - number + (2 : ℂ) • spin 1,
    1 - number + (2 : ℂ) • spin 2]

def gauge (c : Fin 4) : Op := (1 : Local) ⊗ₖ rotation c

private theorem reflection (c : Fin 4) : (rotation c)ᴴ = rotation c := by
  have hn : numberᴴ = number := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [number]
  have hs (k : Fin 3) : (spin k)ᴴ = spin k := spin_hermitian k
  fin_cases c <;> simp [rotation, hn, hs]

set_option maxHeartbeats 1600000 in
-- Verify on the four possible local occupations, including both spin singlets.
private theorem involution (c : Fin 4) : rotation c * rotation c = 1 := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotation, number, spin, Rung.pauli, Rung.X, Rung.Z, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.one_apply, diagonal_apply, Complex.I_mul_I] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem gauge_unitary (c : Fin 4) : (gauge c)ᴴ * gauge c = 1 ∧ gauge c * (gauge c)ᴴ = 1 := by
  simp only [gauge, conjTranspose_kronecker, conjTranspose_one, reflection, ← mul_kronecker_mul,
    one_mul, involution, one_kronecker_one, and_self]

set_option maxHeartbeats 1200000 in
-- The doublon projector commutes also on the pair state, not just the spin sector.
private theorem commute_doublon (c : Fin 4) : rotation c * doublon = doublon * rotation c := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotation, number, doublon, spin, diagonal_apply, Matrix.one_apply]

set_option maxHeartbeats 3600000 in
-- Exhaust four Pauli actions on the three axes, without expanding the tensor product.
private theorem conjugate_spin (c : Fin 4) (k : Fin 3) :
    rotation c * spin k = Rung.d c k • (spin k * rotation c) := by
  ext i j
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
  fin_cases c <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [rotation, number, spin, Rung.d, Rung.pauli, Rung.X, Rung.Z,
      Fin.sum_univ_succ, Matrix.one_apply, diagonal_apply, Complex.real_smul,
      Complex.I_mul_I] <;> ring_nf

theorem interaction_equiv (c : Fin 4) (U : ℝ) (J : Cone.Axes) :
    gauge c * interaction U J * (gauge c)ᴴ = interaction U (fun k => Rung.d c k * J k) := by
  have hc : gauge c * total doublon = total doublon * gauge c := by
    simp only [gauge, total, mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one,
      commute_doublon]
  have hk (k : Fin 3) : gauge c * (left k * right k) =
      Rung.d c k • ((left k * right k) * gauge c) := by
    simp only [gauge, left, right, ← mul_kronecker_mul, one_mul, mul_one, conjugate_spin,
      kronecker_smul]
  have h : gauge c * interaction U J = interaction U (fun k => Rung.d c k * J k) * gauge c := by
    simp only [interaction, mul_add, add_mul, Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm,
      smul_mul_assoc, hc, hk, smul_smul, mul_comm (J _) (Rung.d c _)]
  rw [h, mul_assoc, (gauge_unitary c).2, mul_one]

/-- Every feasible local interaction has the same representative as its absolute
exchange vector. This does not change the model's imposed kinetic restrictions. -/
theorem representative {c : Fin 4} {U t : ℝ} {J A B : Cone.Axes}
    (h : Rung.Witness c U t J A B) :
    gauge c * interaction U J * (gauge c)ᴴ = interaction U (fun k => |J k|) := by
  have he : (fun k => Rung.d c k * J k) = fun k => |J k| := by
    funext k
    rw [← abs_of_nonneg ((h.2.region (Rung.signs c)).1 k), abs_mul]
    rcases Rung.signs c k with e | e <;> simp [e]
  rw [interaction_equiv, he]

end DQMC.Fock
