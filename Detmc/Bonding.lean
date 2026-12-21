import Detmc.RungSymmetry

/-!
# Bonding orbital compression for the standard layer-exchange symmetry

The embedding E below omits a factor 1/√2. We absorb the two factors into 1/2.
This calculation does not require a particular propagator, or even Hermiticity.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace DQMC.Rung

def embed : Matrix Mode (Fin 2) ℂ := Matrix.of fun i j => if i.2 = j then 1 else 0

def bonding (M : Four) : Two := (1 / 2 : ℝ) • (embedᵀ * M * embed)

private theorem embed_left : R 0 * embed = embed * iY := by
  ext ⟨i, a⟩ b
  fin_cases i <;> simp [R, layer, spin, X, embed, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, iY]

private theorem embed_right : iY * embedᵀ = embedᵀ * R 0 := by
  ext a ⟨i, b⟩
  fin_cases i <;> simp [R, layer, spin, X, embed, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, iY]

theorem bonding_one : bonding 1 = 1 := by
  rw [bonding, Matrix.mul_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [embed, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

theorem bonding_invariant {M : Four} (h : Invariant (R 0) M) : Invariant iY (bonding M) := by
  have he : embed.map (starRingEnd ℂ) = embed := by ext i j; simp [embed]
  have ht : embedᵀ.map (starRingEnd ℂ) = embedᵀ := by ext i j; simp [embed]
  apply Invariant.scale
  change iY * ((embedᵀ * M * embed).map (starRingEnd ℂ)) = _
  rw [Matrix.map_mul, Matrix.map_mul, he, ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc, embed_right]
  change embedᵀ * R 0 * bar M * embed = _
  rw [Matrix.mul_assoc embedᵀ, show R 0 * bar M = M * R 0 from h, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (R 0), embed_left, ← Matrix.mul_assoc]

/-- The two-particle matrix element of the exterior lift is this principal minor
in the bonding/antibonding basis. -/
theorem bonding_det {M : Four} (h : Invariant (R 0) M) :
    (bonding M).det =
      ((Complex.normSq (bonding M 0 0) + Complex.normSq (bonding M 0 1) : ℝ) : ℂ) := by
  let C := bonding M
  have hC : iY * bar C = C * iY := bonding_invariant h
  have h₀ : star (C 0 0) = C 1 1 := by
    simpa [iY, bar, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun A : Two => A 1 0) hC
  have h₁ : -star (C 0 1) = C 1 0 := by
    simpa [iY, bar, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun A : Two => A 1 1) hC
  have e : C = !![C 0 0, C 0 1; -star (C 0 1), star (C 0 0)] := by
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · exact h₁.symm
    · exact h₀.symm
  exact (congrArg Matrix.det e).trans (det_kramers_block _ _)

end DQMC.Rung
