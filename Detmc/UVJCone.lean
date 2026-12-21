import Detmc.RungSymmetry

/-!
# The U-V-XYZ parameter domain over the eight-square baseline family

Second stage: beside the six spin squares of `DQMC.Cone`, the rung interaction
`U D + V n₁ n₂ + ∑ₖ Jₖ S₁ₖ S₂ₖ` may also use the two density squares `-C N² + E L²`
with `C, E ≥ 0`, `N = n₁ + n₂`, `L = n₁ - n₂`. Expanding with `n_ℓ² = n_ℓ + 2 n_ℓ↑ n_ℓ↓`
and `S_ℓₖ² = n_ℓ / 4 - n_ℓ↑ n_ℓ↓ / 2`, the density squares contribute `-2 (C + E)` times
the interlayer density (so `V = -2 (C + E)` forces `V ≤ 0`), `2 (E - C)` times the double
occupancy (shifting the spin coupling to `spinU U C E = U + 2 (C - E)`), and the number
term `(E - C) N` (a common chemical potential, harmless for signs).

* `Fits` collects the real coefficients of all eight squares; `Region` is the exact
  parameter domain: per-axis `dₖ Jₖ ≥ 0`, `V ≤ 0`, and budget `4 |U| ≤ ∑ₖ dₖ Jₖ - 4 V`.
* `witness_iff` is the constructive equivalence for a fixed Kramers class `c`: hopping
  compatibility plus `Region` is necessary and sufficient. The deterministic witness
  projects `U` onto `[V, -V]`: `q = max V (min U (-V))`, `C = (-V - q) / 4`,
  `E = (-V + q) / 4`, `spinU U C E = U - q` (the `proj_*` lemmas).
* `V = 0` forces `C = E = 0`; domain, bias and shift fall back to the six-square theory
  of `DQMC.Cone` (`region_zero_iff`, `fits_zero_iff`, `witness_zero_iff`), so the zero
  slice does not enlarge the region.
* Degenerate cases: without exchange the condition is `V ≤ -|U|`; a vanishing total
  budget forces `U = V = J = 0`; the isotropic standard class is
  `J ≥ 0 ∧ V ≤ 0 ∧ 4 |U| ≤ 3 J - 4 V`.

The exclusion direction is exact **only inside this eight-square family** with real
coefficients at one fixed anti-linear symmetry `R_c K`; it is not a statement about all
particle-number preserving channels. In particular, no antiferromagnetic exchange can
cancel the sign obstruction of a repulsive `V > 0` within this family. See
`docs/uvj-spec.md` for the frozen interface and cross-module conventions.
-/

namespace DQMC.UVJ

/-- Axis triples, as in `DQMC.Cone`. -/
abbrev Axes := Cone.Axes

/-- Hubbard coupling seen by the six spin squares after the density decoupling: the
density squares contain `2 (E - C) D`, so the spin squares must reproduce
`U + 2 (C - E)` times the double occupancy. With the `U / 2` convention of the first
stage the number shift is `U / 2 + 2 (C - E)`; it is *not* `U / 2`, and `spinU / 2`
must not be added twice. -/
def spinU (U C E : ℝ) : ℝ := U + 2 * (C - E)

/-- Real coefficients of the eight-square decomposition: `spin` reuses the six-square
constraints of `DQMC.Cone.Fits` at the shifted coupling, `density` matches the interlayer
density coupling, and the density coefficients are nonnegative. -/
structure Fits (d : Axes) (U V : ℝ) (J A B : Axes) (C E : ℝ) : Prop where
  spin : Cone.Fits d (spinU U C E) J A B
  density : -2 * (C + E) = V
  sum_nonneg : 0 ≤ C
  diff_nonneg : 0 ≤ E

/-- Exact parameter domain of the eight-square family at fixed parity `d`. -/
def Region (d : Axes) (U V : ℝ) (J : Axes) : Prop :=
  (∀ k, 0 ≤ d k * J k) ∧ V ≤ 0 ∧ 4 * |U| ≤ (∑ k, d k * J k) - 4 * V

/-- A rung witness for the U-V-XYZ model: real interlayer hopping compatibility plus
`Fits` at the class parity `Rung.d c`. -/
def Witness (c : Fin 4) (U V t : ℝ) (J A B : Axes) (C E : ℝ) : Prop :=
  Rung.Compatible c t ∧ Fits (Rung.d c) U V J A B C E

/-! ## The deterministic projection witness -/

/-- The density coefficients reproduce `V` exactly. -/
theorem proj_density (U V : ℝ) :
    -2 * ((-V - max V (min U (-V))) / 4 + (-V + max V (min U (-V))) / 4) = V := by
  ring

/-- The projection shifts the spin coupling to `U - q`. -/
theorem proj_spinU (U V : ℝ) :
    spinU U ((-V - max V (min U (-V))) / 4) ((-V + max V (min U (-V))) / 4)
      = U - max V (min U (-V)) := by
  simp only [spinU]
  ring

/-- The sum coefficient is nonnegative. -/
theorem proj_sum_nonneg (U V : ℝ) (hV : V ≤ 0) :
    0 ≤ (-V - max V (min U (-V))) / 4 := by
  have hq : max V (min U (-V)) ≤ -V := max_le (by linarith) (min_le_right U (-V))
  exact div_nonneg (by linarith) (by norm_num)

/-- The difference coefficient is nonnegative. -/
theorem proj_diff_nonneg (U V : ℝ) :
    0 ≤ (-V + max V (min U (-V))) / 4 := by
  have hq : V ≤ max V (min U (-V)) := le_max_left V (min U (-V))
  exact div_nonneg (by linarith) (by norm_num)

/-- Projecting `U` onto the closed interval `[V, -V]` fits the tightened budget:
`|U - q| = max 0 (|U| + V)`, hence `4 |U - q| ≤ s` whenever `4 |U| ≤ s - 4 V` and
`0 ≤ s`. -/
theorem proj_budget (U V : ℝ) (hV : V ≤ 0) (s : ℝ) (hs : 0 ≤ s)
    (h4 : 4 * |U| ≤ s - 4 * V) : 4 * |U - max V (min U (-V))| ≤ s := by
  rcases le_total U (-V) with hU | hU
  · rw [min_eq_left hU]
    rcases le_total V U with hVU | hVU
    · rw [max_eq_right hVU, sub_self, abs_zero, mul_zero]
      exact hs
    · rw [max_eq_left hVU]
      have habsU : |U| = -U := abs_of_nonpos (le_trans hVU hV)
      rw [abs_of_nonpos (show U - V ≤ 0 from by linarith)]
      linarith
  · rw [min_eq_right hU, max_eq_right (show V ≤ -V from by linarith), sub_neg_eq_add,
      abs_of_nonneg (show 0 ≤ U + V from by linarith)]
    have habsU : |U| = U := abs_of_nonneg (by linarith)
    linarith

/-! ## Necessity: exclusion inside the family -/

/-- Per-axis sign conditions follow from the exchange matching alone. -/
theorem Fits.axis_nonneg {d : Axes} {U V : ℝ} {J A B : Axes} {C E : ℝ}
    (h : Fits d U V J A B C E) : ∀ k, 0 ≤ d k * J k := by
  intro k
  rw [← h.spin.exchange k, mul_left_comm, mul_add]
  exact mul_nonneg (by norm_num) (add_nonneg (h.spin.plus k) (h.spin.minus k))

/-- `V ≤ 0` follows from the density matching and coefficient nonnegativity alone. -/
theorem Fits.v_nonpos {d : Axes} {U V : ℝ} {J A B : Axes} {C E : ℝ}
    (h : Fits d U V J A B C E) : V ≤ 0 := by
  rw [← h.density]
  linarith [h.sum_nonneg, h.diff_nonneg]

/-- Necessity: a witness forces the `Region` conditions. As in `Cone.Fits.region`, the
budget part uses the fixed parity `hd`; the per-axis and `V ≤ 0` parts do not. -/
theorem Fits.region {d : Axes} {U V : ℝ} {J A B : Axes} {C E : ℝ}
    (h : Fits d U V J A B C E) (hd : ∀ k, d k = 1 ∨ d k = -1) :
    Region d U V J := by
  obtain ⟨hs, hdens, hc, he⟩ := h
  have hcr := hs.region hd
  refine ⟨hcr.1, ?_, ?_⟩
  · rw [← hdens]
    linarith
  · have h2 : 4 * |U + 2 * (C - E)| ≤ ∑ k, d k * J k := by
      simpa [spinU] using hcr.2
    have hce : |C - E| ≤ C + E := abs_le.mpr ⟨by linarith, by linarith⟩
    have hx1 : U + 2 * (C - E) ≤ |U + 2 * (C - E)| := le_abs_self _
    have hx2 : -(U + 2 * (C - E)) ≤ |U + 2 * (C - E)| := by
      rw [← abs_neg]
      exact le_abs_self _
    have htri : |U| ≤ |U + 2 * (C - E)| + 2 * (C + E) := by
      rw [abs_le]
      constructor <;> linarith
    calc 4 * |U| ≤ 4 * (|U + 2 * (C - E)| + 2 * (C + E)) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
      _ = 4 * |U + 2 * (C - E)| + 8 * (C + E) := by ring
      _ ≤ (∑ k, d k * J k) + 8 * (C + E) := by linarith
      _ = (∑ k, d k * J k) - 4 * V := by rw [← hdens]; ring

/-! ## Constructive sufficiency -/

/-- Main equivalence for a fixed Kramers class `c`: the eight-square family admits a
real witness if and only if the interlayer hopping is compatible and the parameters lie
in `Region`. The exclusion is exact within this family only. -/
theorem witness_iff (c : Fin 4) (U V t : ℝ) (J : Axes) :
    (∃ A B C E, Witness c U V t J A B C E) ↔
      Rung.Compatible c t ∧ Region (Rung.d c) U V J := by
  unfold Witness
  constructor
  · rintro ⟨A, B, C, E, h⟩
    exact ⟨h.1, h.2.region (Rung.signs c)⟩
  · intro h
    have h1 := h.2.1
    have h2 := h.2.2.1
    have h3 := h.2.2.2
    have hs : 0 ≤ ∑ k, Rung.d c k * J k := Finset.sum_nonneg fun k _ => h1 k
    have hub := proj_budget U V h2 (∑ k, Rung.d c k * J k) hs h3
    have hreg : Cone.Region (Rung.d c) (U - max V (min U (-V))) J := ⟨h1, hub⟩
    obtain ⟨A, B, hAB⟩ := hreg.exists_fits (Rung.signs c)
    refine ⟨A, B, (-V - max V (min U (-V))) / 4, (-V + max V (min U (-V))) / 4, h.1,
      ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [proj_spinU]
      exact hAB
    · exact proj_density U V
    · exact proj_sum_nonneg U V h2
    · exact proj_diff_nonneg U V

/-! ## The `V = 0` slice falls back to the six squares -/

/-- `V = 0` forces `C = E = 0` and the six-square constraints at the unshifted coupling:
the zero slice neither enlarges the region nor changes the bias. -/
theorem fits_zero_iff {d : Axes} {U : ℝ} {J A B : Axes} {C E : ℝ} :
    Fits d U 0 J A B C E ↔ C = 0 ∧ E = 0 ∧ Cone.Fits d U J A B := by
  constructor
  · intro h
    have hc0 : C = 0 := by linarith [h.density, h.sum_nonneg, h.diff_nonneg]
    have he0 : E = 0 := by linarith [h.density, h.sum_nonneg, h.diff_nonneg]
    subst hc0
    subst he0
    exact ⟨rfl, rfl, by simpa [spinU] using h.spin⟩
  · rintro ⟨rfl, rfl, hf⟩
    exact ⟨by simpa [spinU] using hf, by norm_num, by norm_num, by norm_num⟩

/-- At `V = 0` the region is exactly the six-square region of `DQMC.Cone`. -/
theorem region_zero_iff (d : Axes) (U : ℝ) (J : Axes) :
    Region d U 0 J ↔ Cone.Region d U J := by
  constructor
  · intro h
    exact ⟨h.1, by simpa using h.2.2⟩
  · intro h
    exact ⟨h.1, le_refl 0, by simpa using h.2⟩

/-- At `V = 0` a witness is exactly a six-square witness of `DQMC.Rung`. -/
theorem witness_zero_iff (c : Fin 4) (U t : ℝ) (J A B : Axes) :
    Witness c U 0 t J A B 0 0 ↔ Rung.Witness c U t J A B := by
  unfold Witness Rung.Witness
  constructor
  · rintro ⟨hc, hf⟩
    exact ⟨hc, by simpa [spinU] using hf.spin⟩
  · rintro ⟨hc, hf⟩
    exact ⟨hc, by simpa [spinU] using hf, by norm_num, by norm_num, by norm_num⟩

/-! ## Degenerate and boundary cases -/

/-- Without exchange (`J ≡ 0`) the model is sign-free exactly when `V ≤ -|U|`. -/
theorem region_zero_J (d : Axes) (U V : ℝ) : Region d U V (0 : Axes) ↔ V ≤ -|U| := by
  have hterm : ∀ k, d k * (0 : Axes) k = 0 := fun _ => by simp
  have hsum : (∑ k, d k * (0 : Axes) k) = 0 := by simp
  constructor
  · intro h
    have h3 : 4 * |U| ≤ (∑ k, d k * (0 : Axes) k) - 4 * V := h.2.2
    rw [hsum] at h3
    linarith
  · intro h
    exact ⟨fun k => le_of_eq (hterm k).symm, by linarith [abs_nonneg U],
      by rw [hsum]; linarith⟩

/-- A vanishing total budget `∑ₖ dₖ Jₖ - 4 V` forces the fully decoupled point
`U = V = J = 0` (with the fixed parity `hd`). -/
theorem eq_zero_of_budget_eq_zero {d : Axes} {U V : ℝ} {J : Axes}
    (h : Region d U V J) (hd : ∀ k, d k = 1 ∨ d k = -1)
    (hz : (∑ k, d k * J k) - 4 * V = 0) :
    U = 0 ∧ V = 0 ∧ ∀ k, J k = 0 := by
  have h1 : ∀ k, 0 ≤ d k * J k := h.1
  have hV : V ≤ 0 := h.2.1
  have h3 : 4 * |U| ≤ (∑ k, d k * J k) - 4 * V := h.2.2
  have hs : 0 ≤ ∑ k, d k * J k := Finset.sum_nonneg fun k _ => h1 k
  have hV0 : V = 0 := by linarith
  have hs0 : (∑ k, d k * J k) = 0 := by linarith
  refine ⟨?_, hV0, fun k => ?_⟩
  · have h4 : 4 * |U| ≤ 0 := by
      rw [hs0, hV0] at h3
      linarith
    have h5 : |U| = 0 := le_antisymm (by linarith) (abs_nonneg U)
    exact abs_eq_zero.mp h5
  · have hterm : d k * J k ≤ (∑ i, d i * J i) :=
      Finset.single_le_sum (f := fun i => d i * J i) (fun i _ => h1 i) (Finset.mem_univ k)
    rw [hs0] at hterm
    have h0 : d k * J k = 0 := le_antisymm hterm (h1 k)
    rcases hd k with e | e
    · rw [e] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    · rw [e] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

/-- Isotropic standard class (`c = 0`, `dₖ = 1`, scalar `J`): the domain is
`J ≥ 0 ∧ V ≤ 0 ∧ 4 |U| ≤ 3 J - 4 V`. -/
theorem region_isotropic (U V J : ℝ) :
    Region (fun _ => (1:ℝ)) U V (fun _ => J) ↔ 0 ≤ J ∧ V ≤ 0 ∧ 4 * |U| ≤ 3 * J - 4 * V := by
  have hsum : (∑ k : Fin 3, (fun _ => (1:ℝ)) k * (fun _ => J) k) = 3 * J := by simp
  constructor
  · intro h
    have h3 : 4 * |U| ≤ (∑ k : Fin 3, (fun _ => (1:ℝ)) k * (fun _ => J) k) - 4 * V := h.2.2
    rw [hsum] at h3
    exact ⟨by simpa using h.1 0, h.2.1, h3⟩
  · intro h
    have h3 : 4 * |U| ≤ 3 * J - 4 * V := h.2.2
    refine ⟨fun _ => by simpa using h.1, h.2.1, ?_⟩
    rw [hsum]
    exact h3

/-- For repulsive `U` the isotropic budget reads `4 (U + V) ≤ 3 J`; the per-axis and
`V ≤ 0` conditions are still required. -/
theorem region_isotropic_nonneg (U V J : ℝ) (hU : 0 ≤ U) :
    Region (fun _ => (1:ℝ)) U V (fun _ => J) ↔ 0 ≤ J ∧ V ≤ 0 ∧ 4 * (U + V) ≤ 3 * J := by
  rw [region_isotropic, abs_of_nonneg hU]
  constructor
  · rintro ⟨hJ, hV, h3⟩
    exact ⟨hJ, hV, by linarith⟩
  · rintro ⟨hJ, hV, h3⟩
    exact ⟨hJ, hV, by linarith⟩

end DQMC.UVJ
