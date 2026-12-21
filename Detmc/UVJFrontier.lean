import Detmc.UVJOperators
import Detmc.UVJRayCone

/-!
# Ordinary time reversal for the U–V–XYZ rung

`R = 1 ⊗ iY` does not exchange layers. Both densities are even and both spins
are odd. This file checks the projection and Fock identity of its eight squares,
the field normalization and configuration sign. It does not formalize the more
general exterior-square/moment argument in `docs/uvj-frontier.md`.
-/

open Matrix
open scoped Kronecker
noncomputable section
namespace DQMC.UVJFrontier

open Cone (Axes)
open Rung (Mode Two Four)

/-- Here both spin coefficients are nonnegative, and both density coefficients
in the Hamiltonian are nonpositive: `+A Σ² + B Δ² - C N² - E L²`. -/
structure Fits (U V : ℝ) (J A B : Axes) (C E : ℝ) : Prop where
  exchange : ∀ k, 2 * (A k - B k) = J k
  density : 2 * (E - C) = V
  onsite : (∑ k, (A k + B k)) = -2 * (U + 2 * (C + E))
  sum_spin : ∀ k, 0 ≤ A k
  diff_spin : ∀ k, 0 ≤ B k
  sum_density : 0 ≤ C
  diff_density : 0 ≤ E

def Region (U V : ℝ) (J : Axes) : Prop :=
  (∑ k, |J k|) + 4 * |V| ≤ -4 * U

theorem fits_iff (U V : ℝ) (J : Axes) :
    (∃ A B C E, Fits U V J A B C E) ↔ Region U V J := by
  constructor
  · rintro ⟨A, B, C, E, h⟩
    have hv : |V| ≤ 2 * (C + E) := by
      rw [abs_le]; constructor <;> linarith [h.density, h.sum_density, h.diff_density]
    have hj : (∑ k, |J k|) ≤ 2 * ∑ k, (A k + B k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [abs_le]; constructor <;> linarith [h.exchange k, h.sum_spin k, h.diff_spin k]
    unfold Region
    linarith [h.onsite]
  · intro h
    let a := -U - (∑ k, |J k|) / 4
    have ha : |V| ≤ a := by unfold Region at h; dsimp [a]; linarith
    refine ⟨fun k => (|J k| + J k) / 4, fun k => (|J k| - J k) / 4,
      (a - V) / 4, (a + V) / 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k; ring
    · ring
    · calc
        _ = ∑ k, |J k| / 2 := by apply Finset.sum_congr rfl; intro k _; ring
        _ = _ := by rw [← Finset.sum_div]; dsimp [a]; ring
    · intro k; linarith [neg_le_abs (J k)]
    · intro k; linarith [le_abs_self (J k)]
    · linarith [le_abs_self V]
    · linarith [neg_le_abs V]

/-- Inside the strict ordinary-time-reversal region no signed class-0 ray
cone applies. In particular changing two axes at zero hopping cannot help. -/
theorem strict_separation {U V : ℝ} {J d : Axes}
    (h : (∑ k, |J k|) + 4 * |V| < -4 * U) (hd : ∀ k, d k = 1 ∨ d k = -1) :
    ¬ UVJRay.RayCond U V (fun k => d k * J k) := by
  intro hc
  have hsum : (∑ k, d k * J k) ≤ ∑ k, |J k| := by
    apply Finset.sum_le_sum
    intro k _
    rcases hd k with hi | hi
    · simpa [hi] using le_abs_self (J k)
    · simpa [hi] using neg_le_abs (J k)
  linarith [hc.2.2.1, neg_le_abs U, neg_le_abs V]

/-- The original Fock decomposition uses `-B` and `+E`. Flip both parameters;
`d = 0` only bypasses its sign constraints in this algebraic reuse. -/
theorem Fits.rewrite {U V C E : ℝ} {J A B : Axes} (h : Fits U V J A B C E) :
    UVJ.interaction U V J =
      (U / 2 + 2 * (C + E)) • Fock.total Fock.number +
      ∑ k, (A k • Fock.observable k false ^ 2 + B k • Fock.observable k true ^ 2) +
      UVJ.densitySquare C (-E) := by
  have hs : Cone.Fits 0 (U + 2 * (C - -E)) J A (-B) := by
    refine ⟨fun k => ?_, ?_, by simp, by simp⟩
    · simpa [sub_eq_add_neg] using h.exchange k
    · calc
        _ = ∑ k, -(A k + B k) := by apply Finset.sum_congr rfl; intro k _; simp; ring
        _ = _ := by rw [Finset.sum_neg_distrib, h.onsite]; ring
  rw [UVJ.rewrite_interaction hs (show -2 * (C + -E) = V by linarith [h.density]),
      UVJ.decomposition_eq]
  simp [UVJ.numberShift]

def R : Four := (1 : Two) ⊗ₖ Rung.iY

theorem square : R * bar R = -1 := by
  apply lattice_square (R := Rung.iY) (m := Fin 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num [Rung.iY, bar, Matrix.one_apply]

theorem spin_invariant (k : Fin 3) (diff : Bool) :
    Invariant R (Complex.I • Rung.spinBilinear k diff) := by
  have hs : Invariant Rung.iY (Complex.I • Rung.pauli k) := by
    unfold Invariant
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num [Rung.iY, Rung.pauli, Rung.X, Rung.Z, bar, Complex.I_mul_I]
  rw [Rung.spinBilinear, smul_comm, ← kronecker_smul]
  apply Invariant.scale
  apply hs.lift
  cases diff
  · exact bar_one
  · ext i j; fin_cases i <;> fin_cases j <;> simp [bar, Rung.Z]

theorem density_invariant (diff : Bool) : Invariant R (UVJ.densityBilinear diff) := by
  cases diff
  · exact Invariant.one _
  · apply (Invariant.one Rung.iY).lift
    ext i j; fin_cases i <;> fin_cases j <;> simp [bar, Rung.Z]

theorem hopping_invariant (t : ℝ) : Invariant R (Rung.hopping t) := by
  apply Invariant.scale
  apply (Invariant.one Rung.iY).lift
  ext i j; fin_cases i <;> fin_cases j <;> simp [bar, Rung.X]

/-- Normalization of each Gaussian, `spin = true` for either spin field and
`spin = false` for either density field. `w` denotes the nonnegative weight. -/
theorem hs_sq {dt w : ℝ} (ht : 0 ≤ dt) (hw : 0 ≤ w) (spin : Bool) :
    ((Real.sqrt (2 * dt * w) : ℂ) * (if spin then Complex.I else 1)) ^ 2 / 2 =
      ((-dt * (if spin then w else -w) : ℝ) : ℂ) := by
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  cases spin <;> simp [Complex.I_sq] <;> ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The real field entries absorb the real Gaussian amplitude. -/
def generator (t shift : ℝ) : UVJ.Term ι → Matrix (ι × Mode) (ι × Mode) ℂ
  | .kinetic K => (K.map Complex.ofReal) ⊗ₖ (1 : Four)
  | .shift => shift • 1
  | .transverse => (1 : Matrix ι ι ℂ) ⊗ₖ Rung.hopping t
  | .aux site k diff x => x •
      (single site site (1 : ℂ) ⊗ₖ (Complex.I • Rung.spinBilinear k diff))
  | .dens site diff x => x •
      (single site site (1 : ℂ) ⊗ₖ UVJ.densityBilinear diff)

theorem generator_invariant (t shift : ℝ) (a : UVJ.Term ι) :
    Invariant ((1 : Matrix ι ι ℂ) ⊗ₖ R) (generator t shift a) := by
  cases a with
  | kinetic K =>
    apply (Invariant.one _).lift
    ext i j; simp [bar]
  | shift => exact (Invariant.one _).scale _
  | transverse => exact (hopping_invariant t).lift _ bar_one
  | aux site k diff x =>
    apply Invariant.scale
    apply (spin_invariant k diff).lift
    ext i j; simp [bar, single_apply]
  | dens site diff x =>
    apply Invariant.scale
    apply (density_invariant diff).lift
    ext i j; simp [bar, single_apply]

theorem sign (t shift : ℝ) {p : ℝ} (hp : 0 ≤ p) (word : List (UVJ.Term ι)) :
    (weight p (word.map (generator t shift))).im = 0 ∧
    0 ≤ (weight p (word.map (generator t shift))).re := by
  apply weight_nonneg (lattice_square (m := ι) square) hp
  intro M hM
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hM
  exact generator_invariant t shift a

end DQMC.UVJFrontier
