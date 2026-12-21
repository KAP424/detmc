import Detmc.RungSymmetry

/-! # Spin squares on one rung, in the basis (empty, up, down, double) on each layer -/

open Matrix
open scoped Kronecker
noncomputable section

namespace DQMC.Fock
open Cone

abbrev Local := Matrix (Fin 4) (Fin 4) ℂ
abbrev State := Fin 4 × Fin 4
abbrev Op := Matrix State State ℂ

def number : Local := diagonal ![0, 1, 1, 2]
def doublon : Local := diagonal ![0, 0, 0, 1]

/-- The local spin vanishes on both singlets. Reuse the one-particle Pauli convention. -/
def spin (k : Fin 3) : Local :=
  let p := Rung.pauli k
  (1 / 2 : ℂ) • !![0,0,0,0; 0,p 0 0,p 0 1,0; 0,p 1 0,p 1 1,0; 0,0,0,0]

set_option maxHeartbeats 1200000 in
-- Three explicit 4x4 complex matrix products.
theorem spin_sq (k : Fin 3) : spin k * spin k =
    (1 / 4 : ℝ) • number + (-1 / 2 : ℝ) • doublon := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spin, Rung.pauli, Rung.X, Rung.Z, number, doublon, mul_apply, Fin.sum_univ_succ,
      Matrix.diagonal_apply, Complex.real_smul, Complex.I_mul_I] <;> ring_nf <;>
    norm_num [Complex.I_sq]

theorem spin_hermitian (k : Fin 3) : (spin k).IsHermitian := by
  rw [IsHermitian]
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spin, Rung.pauli, Rung.X, Rung.Z]

def total (M : Local) : Op := M ⊗ₖ (1 : Local) + (1 : Local) ⊗ₖ M
def left (k : Fin 3) : Op := spin k ⊗ₖ (1 : Local)
def right (k : Fin 3) : Op := (1 : Local) ⊗ₖ spin k
def observable (k : Fin 3) (diff : Bool) : Op :=
  if diff then left k - right k else left k + right k

theorem hermitian (k : Fin 3) (diff : Bool) : (observable k diff).IsHermitian := by
  have hs : (spin k)ᴴ = spin k := spin_hermitian k
  cases diff <;> simp [IsHermitian, observable, left, right, conjTranspose_kronecker, hs]

theorem squares (k : Fin 3) : left k * left k + right k * right k =
    (1 / 4 : ℝ) • total number + (-1 / 2 : ℝ) • total doublon := by
  rw [left, right, ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, spin_sq,
    add_kronecker, kronecker_add, smul_kronecker, smul_kronecker, kronecker_smul, kronecker_smul]
  simp only [total, smul_add]
  abel

def interaction (U : ℝ) (J : Axes) : Op :=
  U • total doublon + ∑ k, J k • (left k * right k)

def decomposition (U : ℝ) (A B : Axes) : Op :=
  (U / 2) • total number + ∑ k, (A k • (observable k false ^ 2) - B k • (observable k true ^ 2))

theorem rewrite_interaction {d J A B : Axes} {U : ℝ} (h : Fits d U J A B) :
    interaction U J = decomposition U A B := by
  let P : Op := (1 / 4 : ℝ) • total number + (-1 / 2 : ℝ) • total doublon
  have term (k : Fin 3) : A k • (observable k false ^ 2) - B k • (observable k true ^ 2) =
      J k • (left k * right k) - (B k - A k) • P := by
    have comm : right k * left k = left k * right k := by
      simp only [right, left, ← mul_kronecker_mul, mul_one, one_mul]
    have e : P = left k * left k + right k * right k := (squares k).symm
    rw [e, ← h.exchange k]
    simp only [observable, Bool.false_eq_true, ↓reduceIte, pow_two, add_mul, mul_add,
      sub_mul, mul_sub, comm]
    module
  unfold interaction decomposition
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, h.onsite]
  dsimp only [P]
  module

end DQMC.Fock
