import Mathlib

/-!
# The diagonal spin-square ansatz on one rung

For each axis k, use `Aₖ (S₁ + S₂)ₖ² - Bₖ (S₁ - S₂)ₖ²`.
The sign `dₖ` is the parity of the difference under a *fixed* anti-linear map;
the sum has opposite parity. The witness is signed: A and B may both be negative.
Completeness below is only for these six squares, not all HS decompositions.
-/

namespace DQMC.Cone

abbrev Axes := Fin 3 → ℝ

/-- Linear constraints on a square decomposition, including both sign constraints. -/
structure Fits (d : Axes) (U : ℝ) (J A B : Axes) : Prop where
  exchange : ∀ k, 2 * (A k + B k) = J k
  onsite : (∑ k, (B k - A k)) = 2 * U
  plus : ∀ k, 0 ≤ d k * A k
  minus : ∀ k, 0 ≤ d k * B k

/-- `d` fixes the accessible exchange octant. Its total exchange sets the U budget. -/
def Region (d : Axes) (U : ℝ) (J : Axes) : Prop :=
  (∀ k, 0 ≤ d k * J k) ∧ 4 * |U| ≤ ∑ k, d k * J k

variable {d J A B : Axes} {U : ℝ}

theorem Fits.region (h : Fits d U J A B) (hd : ∀ k, d k = 1 ∨ d k = -1) :
    Region d U J := by
  constructor
  · intro k
    rw [← h.exchange k, mul_left_comm, mul_add]
    exact mul_nonneg (by norm_num) (add_nonneg (h.plus k) (h.minus k))
  have hbound (k : Fin 3) : 2 * |B k - A k| ≤ d k * J k := by
    have hp := h.plus k
    have hm := h.minus k
    rw [← h.exchange k]
    rcases hd k with e | e <;> rw [e] at hp hm ⊢ <;>
      rcases le_total (A k) (B k) with hle | hle
    all_goals first | rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                    | rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    all_goals linarith
  calc
    4 * |U| = 2 * |∑ k, (B k - A k)| := by
      rw [h.onsite, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]; ring
    _ ≤ 2 * ∑ k, |B k - A k| := by
      gcongr
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => hbound k

/-- A constructive converse. The same bias is shared by all axes, including zero axes. -/
theorem Region.exists_fits (h : Region d U J) (hd : ∀ k, d k = 1 ∨ d k = -1) :
    ∃ A B, Fits d U J A B := by
  let s := ∑ k, d k * J k
  have budget : 4 * |U| ≤ s := h.2
  obtain ⟨r, hr, hrU⟩ : ∃ r : ℝ, |r| ≤ 1 ∧ r * s = 4 * U := by
    by_cases hs : s = 0
    · have hu : U = 0 := abs_eq_zero.mp (by linarith [abs_nonneg U])
      exact ⟨0, by simp, by simp [hu]⟩
    have hs' : 0 < s := lt_of_le_of_ne (by linarith [abs_nonneg U]) (Ne.symm hs)
    refine ⟨4 * U / s, ?_, div_mul_cancel₀ _ hs⟩
    rw [abs_div, abs_mul, abs_of_pos hs', abs_of_pos (by norm_num : (0 : ℝ) < 4),
      div_le_iff₀ hs', one_mul]
    exact budget
  let A : Axes := fun k => (1 - r * d k) * J k / 4
  let B : Axes := fun k => (1 + r * d k) * J k / 4
  have bound (k : Fin 3) : |r * d k| ≤ 1 := by
    rw [abs_mul, show |d k| = 1 by rcases hd k with e | e <;> simp [e], mul_one]
    exact hr
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro k; dsimp [A, B]; ring
  · calc
      _ = ∑ k, r / 2 * (d k * J k) := by
        apply Finset.sum_congr rfl; intro k _; dsimp [A, B]; ring
      _ = 2 * U := by rw [← Finset.mul_sum]; change r / 2 * s = _; linarith
  · intro k
    have e : d k * A k = (1 - r * d k) * (d k * J k) / 4 := by dsimp [A]; ring
    rw [e]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (abs_le.mp (bound k)).2) (h.1 k)) (by norm_num)
  · intro k
    have e : d k * B k = (1 + r * d k) * (d k * J k) / 4 := by dsimp [B]; ring
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith [(abs_le.mp (bound k)).1]) (h.1 k)) (by norm_num)

theorem exists_iff (hd : ∀ k, d k = 1 ∨ d k = -1) :
    (∃ A B, Fits d U J A B) ↔ Region d U J :=
  ⟨fun ⟨_, _, h⟩ => h.region hd, fun h => h.exists_fits hd⟩

/-- In the standard AF sector, for repulsive U, the threshold is exactly 3J = 4U. -/
theorem isotropic_iff (U J : ℝ) (hU : 0 ≤ U) :
    (∃ A B, Fits (fun _ => 1) U (fun _ => J) A B) ↔ 4 * U ≤ 3 * J := by
  rw [exists_iff (fun _ => Or.inl rfl)]
  suffices 4 * U ≤ 3 * J → 0 ≤ J by simpa [Region, abs_of_nonneg hU]
  intro h; linarith

end DQMC.Cone
