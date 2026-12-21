import Detmc.Bonding

/-!
# Necessary bound from two compressed moments

This is a conditional obstruction. The one- and two-particle matching equations
are inputs; the theorem does not assume they apply to arbitrary DQMC schemes.
-/

open Filter
open scoped Topology
noncomputable section
namespace DQMC.Rung

/-- An exact, normalized finite mixture reproducing the two selected matrix elements.
The number of fields, their probabilities and the matrices may depend on the step. -/
def Matches (U J dt : ℝ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (M : Fin n → Four), (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1 ∧
    (∀ s, Invariant (R 0) (M s)) ∧
    (∑ s, p s * (bonding (M s) 0 0).re) = 1 ∧
    (∑ s, p s * (bonding (M s)).det.re) = (Real.exp (-U * dt) + Real.exp (3 * J / 4 * dt)) / 2

theorem Matches.lower {U J dt : ℝ} (h : Matches U J dt) :
    1 ≤ (Real.exp (-U * dt) + Real.exp (3 * J / 4 * dt)) / 2 := by
  obtain ⟨n, p, M, hp, hn, hi, h₁, h₂⟩ := h
  have one (s : Fin n) : 2 * (bonding (M s) 0 0).re - 1 ≤ (bonding (M s)).det.re := by
    rw [bonding_det (hi s), Complex.ofReal_re, Complex.normSq_apply]
    nlinarith [sq_nonneg ((bonding (M s) 0 0).re - 1), sq_nonneg (bonding (M s) 0 0).im,
      Complex.normSq_nonneg (bonding (M s) 0 1)]
  rw [← h₂]
  calc
    1 = ∑ s, (2 * (p s * (bonding (M s) 0 0).re) - p s) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h₁, hn]; norm_num
    _ ≤ _ := Finset.sum_le_sum fun s _ => by
      linarith only [mul_le_mul_of_nonneg_left (one s) (hp s)]

/-- The right derivative at zero excludes all sufficiently small steps below 4U/3.
No uniformity in the mixture is required. This is *not* a general sign-problem no-go. -/
theorem necessary_of_matches {U J : ℝ} (h : ∀ᶠ dt in 𝓝[>] (0 : ℝ), Matches U J dt) :
    4 * U ≤ 3 * J := by
  let f := fun dt : ℝ => (Real.exp (-U * dt) + Real.exp (3 * J / 4 * dt)) / 2
  have he (a : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (a * t)) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul a).exp
  have hd : HasDerivAt f ((-U + 3 * J / 4) / 2) 0 := ((he (-U)).add (he (3 * J / 4))).div_const 2
  have hlim : 0 ≤ (-U + 3 * J / 4) / 2 := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [h, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    have h0 : f 0 = 1 := by norm_num [f]
    rw [zero_add, h0, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr ht.lower)
  linarith

end DQMC.Rung
