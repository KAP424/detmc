import Detmc.UVJFrontier

/-!
# A real contraction criterion and the four-square band-gap branch

The sign theorem is conditional on real matrix paths and contraction of an
even function on vectors; the function need not be positive definite. The
specialization to the metric `-X`, the spectral test for the kinetic factor
and the charge estimates are given separately in `docs/uvj-frontier.md`.
-/

open Matrix Filter Topology
noncomputable section
namespace DQMC.UVJFrontier

section RealPath
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A strictly contracting matrix for an even quadratic form cannot fix a
nonzero vector up to sign; no normality or diagonalizability is required. -/
theorem det_ne_zero_of_strict {q : (n → ℝ) → ℝ} (he : ∀ x, q (-x) = q x)
    {B : Matrix n n ℝ} (hs : ∀ x, x ≠ 0 → q (B *ᵥ x) < q x) :
    (1 + B).det ≠ 0 := by
  intro hd
  obtain ⟨x, hx, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  rw [Matrix.add_mulVec, Matrix.one_mulVec] at h
  have hb : B *ᵥ x = -x := neg_eq_of_add_eq_zero_right h |>.symm
  have hlt := hs x hx
  rw [hb, he] at hlt
  exact (lt_irrefl _ hlt)

theorem det_pos_of_strict_path {q : (n → ℝ) → ℝ} (he : ∀ x, q (-x) = q x)
    {B : ℝ → Matrix n n ℝ} (hc : Continuous B) (h0 : B 0 = 1)
    (hs : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ x, x ≠ 0 → q (B s *ᵥ x) < q x) :
    0 < (1 + B 1).det := by
  have hp : 0 < (1 + B 0).det := by
    rw [h0, ← two_smul ℝ (1 : Matrix n n ℝ), det_smul, det_one]
    positivity
  by_contra! hn
  have hd : Continuous (fun s => (1 + B s).det) := (continuous_const.add hc).matrix_det
  obtain ⟨s, hmem, hz⟩ := intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1)
    hd.continuousOn (show (0 : ℝ) ∈ Set.Icc (1 + B 1).det (1 + B 0).det from ⟨hn, hp.le⟩)
  rcases hmem.1.eq_or_lt with h | h
  · subst s; exact hp.ne' hz
  · exact det_ne_zero_of_strict he (hs s ⟨h, hmem.2⟩) hz

/-- A path of weak contractions from identity suffices, provided an arbitrary
strict regularizing path `D` tending to identity is available. Apply this to
`q x = xᵀηx` and `D t = exp(-t η)`, with `η² = I`. -/
theorem det_nonneg_of_path {q : (n → ℝ) → ℝ} (he : ∀ x, q (-x) = q x)
    {B D : ℝ → Matrix n n ℝ} (hc : Continuous B) (h0 : B 0 = 1)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, q (B s *ᵥ x) ≤ q x)
    (hd : Continuous D) (hd0 : D 0 = 1)
    (hs : ∀ t : ℝ, 0 < t → ∀ x, x ≠ 0 → q (D t *ᵥ x) < q x) :
    0 ≤ (1 + B 1).det := by
  have hg : Continuous (fun t => (1 + B 1 * D t).det) :=
    (continuous_const.add (continuous_const.mul hd)).matrix_det
  have ht := hg.tendsto' 0 (1 + B 1).det (by simp [hd0])
  apply ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with t (htp : 0 < t)
  have hcon : Continuous (fun s => B s * D (t * s)) :=
    hc.mul (hd.comp (continuous_const.mul continuous_id))
  have hpos : 0 < (1 + B 1 * D (t * 1)).det := by
    apply det_pos_of_strict_path he hcon (by simp [h0, hd0])
    intro s hmem x hx
    rw [← Matrix.mulVec_mulVec]
    exact lt_of_le_of_lt (hB s ⟨hmem.1.le, hmem.2⟩ _) (hs _ (mul_pos htp hmem.1) x hx)
  simpa using hpos.le

end RealPath

/-- Gap branch: the four terms in `H` are `-V L²/2`, `-Jx Δx²/2`,
`+Jy Σy²/2`, `-Jz Δz²/2`. The total scalar number shift is `U/2 + V`. -/
theorem gap_rewrite {U V x y z : ℝ} (hu : 4 * (U + V) = x - y + z) :
    UVJ.interaction U V ![x, y, z] =
      (U / 2 + V) • Fock.total Fock.number +
      (-(x / 2) • Fock.observable 0 true ^ 2 +
         (y / 2) • Fock.observable 1 false ^ 2 -
         (z / 2) • Fock.observable 2 true ^ 2) +
      (-V / 2) • (UVJ.densityDiff * UVJ.densityDiff) := by
  have hs : Cone.Fits 0 (U + 2 * (0 - -V / 2)) ![x, y, z]
      ![0, y / 2, 0] ![x / 2, 0, z / 2] := by
    refine ⟨?_, ?_, by simp, by simp⟩
    · intro k; fin_cases k <;> simp <;> ring
    · rw [UVJRay.sum_univ_three]; simp; linarith
  rw [UVJ.rewrite_interaction hs (show -2 * (0 + -V / 2) = V by ring), UVJ.decomposition_eq]
  simp [UVJ.numberShift, UVJ.densitySquare, Fin.sum_univ_succ]
  module

/-- Strict separation of a relatively open family, not only the listed point. -/
theorem gap_separation {U V x y z : ℝ} (hu : 4 * (U + V) = x - y + z)
    (hx : 0 < x) (hz : 0 < z) (hy : y < 4 * V) :
    ¬ UVJRay.RayCond U V ![x, y, z] ∧ ¬ Region U V ![x, y, z] := by
  constructor
  · exact fun h => hy.not_ge (h.1 1)
  · intro hp
    unfold Region at hp
    rw [UVJRay.sum_univ_three] at hp
    change |x| + |y| + |z| + 4 * |V| ≤ -4 * U at hp
    linarith [le_abs_self V, le_abs_self x, le_abs_self y, le_abs_self z]

end DQMC.UVJFrontier
