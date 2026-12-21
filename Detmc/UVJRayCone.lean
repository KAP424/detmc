import Detmc.UVJCone

/-!
# The c=0 singlet/triplet ray extension of the UVJ parameter domain

Pure parameter-level Lean projection of the local XYZ pair-ray candidates that were
verified numerically by the t8 CAR oracle. Fix the standard class `c = 0` (parity
`d ≡ 1`). A *ray family* is given by a singlet weight `h ≥ 0` and triplet weights
`r : Axes` with `rᵢ ≥ 0`, `R = ∑ rᵢ`; it transforms the coefficients to

    V' = V - h + R,     J'ᵢ = Jᵢ - 4h - 4R + 8rᵢ ,

and `RayRegion U V J` says that some such ray turns `(U, V', J')` into a point of
`UVJ.Region (fun _ => 1) U V' J'`. The projected criterion `RayCond` is explicit:

    ∀ i, 4V ≤ Jᵢ;   ∀ i ≠ j, 0 ≤ Jᵢ + Jⱼ;   and with s = ∑ Jᵢ:
    4|U| ≤ s - 4V,   4|U| ≤ s - 12V,   ∀ i, 4|U| ≤ s - 4V + 2Jᵢ,

and `rayBudget_iff_maxT` folds the three budget items into the single max-of-T form
`4|U| ≤ s - 4V - 8 * max(0, V, maxᵢ(-Jᵢ/4))`.

Necessity reads off the substitution: the budget becomes `s - 4V - 8(h+R)`, density
gives `V ≤ h - R ≤ h + R`, the axes give `Jᵢ ≥ 4(h-R) + 8(R-rᵢ)` and
`Jᵢ + Jⱼ ≥ 8h + 8(R - rᵢ - rⱼ)`. Sufficiency splits into three cases: `V > 0` with
`h = V, r = 0`; `V ≤ 0` with all axes nonnegative and the zero ray; and `V ≤ 0` with
exactly one negative axis `k` (uniqueness is forced by the pair condition) where
`r_k = -J_k / 4`, `h = 0`.

Scope caveats (per the task contract): this is **only** the algebraic projection of the
ray constraints. It is not a CAR identity for the ray squares (checked numerically by
the t8/t6 oracle, not formalized here), not a full Gram/Fierz classification, and not a
new Lean theorem about physical sign-freeness; no novelty is claimed. Note also that the
extension never *loosens* the baseline budget: every witness satisfies
`4|U| ≤ s - 4V - 8(h+R) ≤ s - 4V`, so a reading of "max form" as
`4|U| ≤ max(s-4V, s-12V, maxᵢ(s-4V+2Jᵢ))` is falsified (e.g. `V = -1`, `J ≡ 10`,
`4|U| = 43` passes that bound although no ray can reach the needed budget); the correct
single-inequality form is the max-of-T form proved below.
-/

namespace DQMC.UVJRay

open DQMC.UVJ

/-- Axis triples, as in `DQMC.UVJ`. -/
abbrev Axes := UVJ.Axes

/-- Density coefficient after the ray substitution: `V' = V - h + R`. -/
def rayV (V : ℝ) (h : ℝ) (r : Axes) : ℝ := V - h + ∑ j, r j

/-- Exchange coefficients after the ray substitution: `J'ᵢ = Jᵢ - 4h - 4R + 8rᵢ`. -/
def rayJ (J : Axes) (h : ℝ) (r : Axes) : Axes :=
  fun i => J i - 4 * h - 4 * ∑ j, r j + 8 * r i

/-- Explicit feasibility of the extended family at `c = 0`. -/
def RayRegion (U V : ℝ) (J : Axes) : Prop :=
  ∃ h r, 0 ≤ h ∧ (∀ i, 0 ≤ r i) ∧
    UVJ.Region (fun _ => (1:ℝ)) U (rayV V h r) (rayJ J h r)

/-- Explicit projected criterion: axis dominance of `4V`, pairwise axis sums, and the
three budget forms (jointly equivalent to the single max-of-T form of
`rayBudget_iff_maxT`). -/
def RayCond (U V : ℝ) (J : Axes) : Prop :=
  (∀ i, 4 * V ≤ J i) ∧
  (∀ i j, i ≠ j → 0 ≤ J i + J j) ∧
  4 * |U| ≤ (∑ i, J i) - 4 * V ∧
  4 * |U| ≤ (∑ i, J i) - 12 * V ∧
  ∀ i, 4 * |U| ≤ (∑ i, J i) - 4 * V + 2 * J i

/-- Maximum of the lower bounds on the total ray weight `h + ∑ i, r i`:
`max(0, V, maxᵢ(-Jᵢ/4))`. The constructions attain this minimum for feasible targets. -/
noncomputable def rayTmax (V : ℝ) (J : Axes) : ℝ :=
  max 0 (max V (max (max (-J 0 / 4) (-J 1 / 4)) (-J 2 / 4)))

/-! ## Sum lemmas -/

/-- The `Fin 3` universe sum, expanded (self-contained; the standard library name for
this varies between Mathlib versions). -/
theorem sum_univ_three (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 := by
  have hu : (Finset.univ : Finset (Fin 3)) = insert 2 (insert 1 (insert 0 ∅)) := by
    ext i
    fin_cases i <;> simp
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_empty]
  ring

/-- A constant summand over `Fin 3`. -/
theorem sum_const_three (c : ℝ) : ∑ _k : Fin 3, c = 3 * c := by
  rw [sum_univ_three]
  ring

/-- The exchange sum after the ray substitution: `∑ J'ᵢ = s - 12h - 4R`. -/
theorem rayJ_sum (J : Axes) (h : ℝ) (r : Axes) :
    ∑ k, rayJ J h r k = (∑ k, J k) - 12 * h - 4 * ∑ j, r j := by
  simp only [rayJ, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_const_three,
    ← Finset.mul_sum]
  ring

/-! ## Deterministic constructions (sufficiency, one case each) -/

/-- `V ≤ 0` with all axes nonnegative: the zero ray recovers the baseline UVJ point. -/
theorem ray_region_zero {U V : ℝ} {J : Axes} (hV : V ≤ 0) (hax : ∀ i, 0 ≤ J i)
    (hb1 : 4 * |U| ≤ (∑ i, J i) - 4 * V) : RayRegion U V J := by
  refine ⟨(0:ℝ), (0:Axes), by norm_num, fun i => le_refl 0, ?_⟩
  refine ⟨fun k => by simpa [rayJ] using hax k, by simpa [rayV] using hV,
    by simpa [rayJ, rayV] using hb1⟩

/-- `V > 0`: the singlet ray `h = V` clears the density slice. -/
theorem ray_region_of_posV {U V : ℝ} {J : Axes} (hV : 0 < V) (hA : ∀ i, 4 * V ≤ J i)
    (hb2 : 4 * |U| ≤ (∑ i, J i) - 12 * V) : RayRegion U V J := by
  have hv0 : rayV V V 0 = 0 := by simp [rayV, Finset.sum_const_zero]
  have hsum : ∑ k, rayJ J V 0 k = (∑ k, J k) - 12 * V := by
    rw [rayJ_sum]
    simp
  refine ⟨V, (0:Axes), le_of_lt hV, fun i => le_refl 0, ?_⟩
  refine ⟨fun k => by simpa [rayJ] using hA k, by linarith [hv0], ?_⟩
  simp only [one_mul]
  rw [hsum, hv0]
  linarith [hb2]

/-- Exactly one negative axis `k` (uniqueness is forced by the pair condition):
absorb it into its own triplet ray. -/
theorem ray_region_of_neg_axis {U V : ℝ} {J : Axes} {k : Fin 3}
    (hk : J k < 0) (hA : ∀ i, 4 * V ≤ J i) (hB : ∀ i j, i ≠ j → 0 ≤ J i + J j)
    (hb3 : ∀ i, 4 * |U| ≤ (∑ i, J i) - 4 * V + 2 * J i) : RayRegion U V J := by
  have hr0 : ∀ i, 0 ≤ (if i = k then -J k / 4 else 0) := by
    intro i
    by_cases hik : i = k
    · rw [if_pos hik]; linarith [hk]
    · have h : (if i = k then (-J k / 4 : ℝ) else 0) = 0 := if_neg hik
      linarith [h]
  have hRk : ∑ j, (if j = k then -J k / 4 else 0) = -J k / 4 := by
    simp [Finset.sum_ite_eq']
  have hJval : ∀ i, rayJ J 0 (fun i => if i = k then -J k / 4 else 0) i
      = J i + J k + 8 * (if i = k then -J k / 4 else 0) := by
    intro i
    simp only [rayJ, hRk]
    ring
  have hJk : rayJ J 0 (fun i => if i = k then -J k / 4 else 0) k = 0 := by
    rw [hJval k, if_pos rfl]
    ring
  have hV' : rayV V 0 (fun i => if i = k then -J k / 4 else 0) = V - J k / 4 := by
    simp only [rayV, hRk]
    ring
  have hJne : ∀ i, i ≠ k →
      rayJ J 0 (fun i => if i = k then -J k / 4 else 0) i = J i + J k := by
    intro i hi
    rw [hJval i, if_neg hi]
    ring
  have hsum : ∑ k', rayJ J 0 (fun i => if i = k then -J k / 4 else 0) k'
      = (∑ k', J k') + J k := by
    rw [rayJ_sum, hRk]
    ring
  refine ⟨0, fun i => if i = k then -J k / 4 else 0, by norm_num, hr0, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k'
    by_cases hk'k : k' = k
    · subst hk'k
      simp only [one_mul]
      rw [hJk]
    · simp only [one_mul, hJne k' hk'k]
      exact hB k' k hk'k
  · rw [hV']
    linarith [hA k]
  · simp only [one_mul]
    rw [hsum, hV']
    linarith [hb3 k]

/-! ## The projected criterion -/

/-- Every axis triplet bound is dominated by the maximal total ray weight. -/
theorem rayTmax_ge (V : ℝ) (J : Axes) (i : Fin 3) : -J i / 4 ≤ rayTmax V J := by
  fin_cases i
  · exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_max_right _ _))

/-- The three budget items of `RayCond` fold into the single max-of-T form
`4|U| ≤ s - 4V - 8 * rayTmax V J`. -/
theorem rayBudget_iff_maxT (U V : ℝ) (J : Axes) :
    (4 * |U| ≤ (∑ i, J i) - 4 * V ∧ 4 * |U| ≤ (∑ i, J i) - 12 * V ∧
        ∀ i, 4 * |U| ≤ (∑ i, J i) - 4 * V + 2 * J i) ↔
    4 * |U| ≤ (∑ i, J i) - 4 * V - 8 * rayTmax V J := by
  constructor
  · rintro ⟨hb1, hb2, hb3⟩
    have hW8 : (((∑ i, J i) - 4 * V - 4 * |U|) / 8) * 8 = (∑ i, J i) - 4 * V - 4 * |U| := by
      ring
    have hTm : rayTmax V J ≤ ((∑ i, J i) - 4 * V - 4 * |U|) / 8 := by
      refine max_le ?_ (max_le ?_ (max_le (max_le ?_ ?_) ?_))
      · linarith [hb1, hW8]
      · linarith [hb2, hW8]
      · linarith [hb3 0, hW8]
      · linarith [hb3 1, hW8]
      · linarith [hb3 2, hW8]
    have h8 : 8 * rayTmax V J ≤ (∑ i, J i) - 4 * V - 4 * |U| :=
      calc 8 * rayTmax V J
          ≤ 8 * (((∑ i, J i) - 4 * V - 4 * |U|) / 8) :=
            mul_le_mul_of_nonneg_left hTm (by norm_num)
        _ = (∑ i, J i) - 4 * V - 4 * |U| := by ring
    linarith
  · intro hb
    have h0 : 0 ≤ rayTmax V J := le_max_left 0 _
    have hVl : V ≤ rayTmax V J := le_trans (le_max_left V _) (le_max_right 0 _)
    refine ⟨?_, ?_, ?_⟩
    · linarith [hb, h0]
    · linarith [hb, hVl]
    · intro i
      linarith [hb, rayTmax_ge V J i]

/-- Main theorem: the extended c=0 ray family is feasible exactly when the explicit
projected inequalities hold. -/
theorem ray_region_iff (U V : ℝ) (J : Axes) : RayRegion U V J ↔ RayCond U V J := by
  constructor
  · rintro ⟨h, r, hh, hr, h1, h2, h3⟩
    have hA0 : ∀ k, 0 ≤ rayJ J h r k := fun k => by simpa using h1 k
    have hRpos : ∀ k, r k ≤ ∑ j, r j :=
      fun k => Finset.single_le_sum (f := fun j => r j) (fun j _ => hr j)
        (Finset.mem_univ k)
    have hRge : 0 ≤ ∑ j, r j := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hr i)
    have hsumJ : ∑ k, rayJ J h r k = (∑ k, J k) - 12 * h - 4 * ∑ j, r j :=
      rayJ_sum J h r
    have h3' : 4 * |U| ≤ (∑ k, rayJ J h r k) - 4 * rayV V h r := by simpa using h3
    rw [hsumJ] at h3'
    simp only [rayV] at h3'
    have hbud : 4 * |U| ≤ (∑ k, J k) - 4 * V - 8 * h - 8 * ∑ j, r j := by
      linarith
    have h2' : V - h + ∑ j, r j ≤ 0 := h2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have h1i := hA0 i
      simp only [rayJ] at h1i
      linarith [hRpos i]
    · intro i j hij
      have h1i := hA0 i
      have h1j := hA0 j
      simp only [rayJ] at h1i h1j
      have hR3 : ∑ j, r j = r 0 + r 1 + r 2 := sum_univ_three r
      have hcase : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by
        intro a
        fin_cases a <;> simp
      rcases hcase i with rfl | rfl | rfl <;>
        rcases hcase j with rfl | rfl | rfl
      · exact absurd rfl hij
      · linarith [hr 2]
      · linarith [hr 1]
      · linarith [hr 2]
      · exact absurd rfl hij
      · linarith [hr 0]
      · linarith [hr 1]
      · linarith [hr 0]
      · exact absurd rfl hij
    · linarith [hbud, hh, hRge]
    · linarith [hbud, h2', hRge]
    · intro i
      have h1i := hA0 i
      simp only [rayJ] at h1i
      linarith [hbud, h1i, hRpos i, hh]
  · rintro ⟨hA, hB, hb1, hb2, hb3⟩
    by_cases hVpos : 0 < V
    · exact ray_region_of_posV hVpos hA hb2
    · push_neg at hVpos
      by_cases haxes : ∀ i, 0 ≤ J i
      · exact ray_region_zero hVpos haxes hb1
      · push_neg at haxes
        obtain ⟨k, hk⟩ := haxes
        exact ray_region_of_neg_axis hk hA hB hb3

/-! ## Fixed test points -/

/-- The t8-verified out-of-region point `J = (-8/3, 16/3, 16/3)`. -/
noncomputable def rayJex : Axes := ![(-8 / 3 : ℝ), 16 / 3, 16 / 3]

/-- The known boundary control point `J = 16/3` (isotropic). -/
noncomputable def rayJctl : Axes := fun _ => 16 / 3

/-- The extended c=0 ray family is feasible at the t8-verified point
`(U, V, J) = (1, -1, (-8/3, 16/3, 16/3))`, which no plain UVJ witness of any class
admits (see `ray_example_no_witness`). -/
theorem ray_example_region : RayRegion 1 (-1) rayJex := by
  refine (ray_region_iff 1 (-1) rayJex).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [rayJex]
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · norm_num [rayJex]
    · norm_num [rayJex]
    · norm_num [rayJex]
    · exact absurd rfl hij
    · norm_num [rayJex]
    · norm_num [rayJex]
    · norm_num [rayJex]
    · exact absurd rfl hij
  · norm_num [sum_univ_three, rayJex]
  · norm_num [sum_univ_three, rayJex]
  · intro i
    fin_cases i <;> norm_num [sum_univ_three, rayJex]

/-- At `t = 1/2` no UVJ witness of any of the four Kramers classes exists for the
t8-verified point: class `0` fails the per-axis condition (`J₀ = -8/3 < 0`), and every
other class is incompatible with a real interlayer hopping `t = 1/2 ≠ 0`. -/
theorem ray_example_no_witness (c : Fin 4) (A B : Axes) (C E : ℝ) :
    ¬ UVJ.Witness c 1 (-1) (1 / 2) rayJex A B C E := by
  intro hw
  have hF := hw.2
  rcases hw.1 with hc | hc
  · subst hc
    exfalso
    have hR := hF.region (Rung.signs 0)
    have h1 := hR.1 0
    norm_num [Rung.d, rayJex] at h1
  · norm_num at hc

/-- The known control point `(1, 1, 16/3)` is feasible for the extended family. -/
theorem ray_control_region : RayRegion 1 1 rayJctl := by
  refine (ray_region_iff 1 1 rayJctl).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; norm_num [rayJctl]
  · intro i j _; norm_num [rayJctl]
  · norm_num [sum_univ_three, rayJctl]
  · norm_num [sum_univ_three, rayJctl]
  · intro i; norm_num [sum_univ_three, rayJctl]

/-- The control point's deterministic ray witness `h = V = 1, r = 0` lands exactly on
the known six-square boundary: `V' = 0`, `J' = 4/3`, and the budget is tight
(`4|U| = ∑ J'`, i.e. `3J' = 4U`). -/
theorem ray_control_boundary :
    rayV 1 1 (0 : Axes) = 0 ∧ rayJ rayJctl 1 (0 : Axes) = (fun _ => (4 / 3 : ℝ)) ∧
      UVJ.Region (fun _ => (1:ℝ)) 1 0 (rayJ rayJctl 1 (0 : Axes)) := by
  have hJ : rayJ rayJctl 1 (0 : Axes) = (fun _ => (4 / 3 : ℝ)) := by
    funext i
    simp [rayJ, rayJctl, Finset.sum_const_zero]
    norm_num
  refine ⟨?_, hJ, ?_⟩
  · simp [rayV, Finset.sum_const_zero]
  · rw [hJ]
    exact (UVJ.region_isotropic 1 0 (4 / 3)).mpr ⟨by norm_num, by norm_num, by norm_num⟩

end DQMC.UVJRay
