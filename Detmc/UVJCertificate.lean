import Detmc.UVJCone
import Detmc.UVJOperators

/-!
# Semantic certificates for the U-V-XYZ rung

Assembles `DQMC.UVJCone` (feasibility of the eight-square family) and
`DQMC.UVJOperators` (density-square algebra, real/imaginary fields, lattice
generators) into the public semantic API of the second stage, mirroring the
first-stage `DQMC.Rung.Certified`:

* `Certified c U V t J A B C E` collects, for one fixed Kramers class `c`, the
  feasibility witness; the complete local 16-state rewrite **with the correct
  number shift** `numberShift U C E = U / 2 + 2 * (C - E)` (never `U / 2`,
  never `spinU / 2` twice); the kinetic symmetry; **explicit** single-square
  Hubbard-Stratonovich identities for all eight squares on the concrete
  16-state matrices — the six spin squares from the first stage and the two
  density squares `-C N²`, `E L²` with `N = n₁ + n₂` and `L = n₁ - n₂` proved
  Hermitian; **both** generator factors (spin `aux` and density `dens`);
  per-configuration nonnegative real weights on any finite lattice; and the
  `det (I + B)` form of the minors.
* `Witness.sound` derives the whole certificate from the feasibility witness.
* `certified_of_region` states the **existence form** of the pipeline:
  compatibility plus `Region` imply *some* certificate. The deterministic
  projection of `UVJCone` is the construction behind the existence, not part
  of the statement.
* `excluded` is the exact exclusion **inside the eight-square family**: outside
  `Rung.Compatible c t ∧ Region (Rung.d c) U V J` no real coefficients
  `A B C E` admit a witness. This is not a statement about arbitrary
  particle-number preserving channels.
* `certified_zero` is **one direction** of the `V = 0` correspondence: a
  first-stage witness yields an eight-square certificate; the converse is not
  claimed here.
-/

open Matrix MeasureTheory ProbabilityTheory NormedSpace
open scoped Kronecker
noncomputable section

namespace DQMC.UVJ

open Cone Rung

/-! ## Hermiticity of the concrete density operators -/

/-- The one-layer occupation matrix is Hermitian. -/
theorem number_hermitian : Fock.numberᴴ = Fock.number := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fock.number]

/-- The total density `N` on the rung is Hermitian. -/
theorem total_number_hermitian : (Fock.total Fock.number)ᴴ = Fock.total Fock.number := by
  simp only [Fock.total, conjTranspose_add, conjTranspose_kronecker, conjTranspose_one,
    number_hermitian]

/-- The density difference `L` on the rung is Hermitian. -/
theorem densityDiff_hermitian : densityDiffᴴ = densityDiff := by
  simp only [densityDiff, conjTranspose_kronecker, conjTranspose_one, number_hermitian,
    conjTranspose_sub]

/-! ## The two generator factors -/

/-- The spin auxiliary entry of the UVJ generator, in the Gaussian-identity
form: one factor, one exponential, exactly as in the first stage. -/
theorem generator_aux {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Fin 4) (U C E t : ℝ)
  (A B : Axes) (dt : ℝ)
    (i : ι) (k : Fin 3) (diff : Bool) (x : ℝ) :
    generator c U C E t A B dt (.aux i k diff x) =
      (hsParameter c A B dt k diff * x) •
        (single i i (1 : ℂ) ⊗ₖ spinBilinear k diff) := by
  rw [generator, field, spinBilinear, kronecker_smul, kronecker_smul, kronecker_smul,
    kronecker_smul, hsParameter]
  ext p q
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  ring

/-! ## The assembled semantic certificate -/

/-- Semantic certificate for one Kramers class `c`: feasibility, complete local
rewrite with the correct shift, kinetic symmetry, explicit single-square HS for
all eight squares on the 16-state matrices, both generator factors,
ordered-word invariance with per-configuration nonnegative weights, and the
determinant form of the minors. -/
structure Certified (c : Fin 4) (U V t : ℝ) (J A B : Axes) (C E : ℝ) : Prop where
  fits : Witness c U V t J A B C E
  rewrite : interaction U V J = decomposition U A B C E
  shift : decomposition U A B C E
      = numberShift U C E • Fock.total Fock.number
        + ∑ k, (A k • Fock.observable k false ^ 2 - B k • Fock.observable k true ^ 2)
        + densitySquare C E
  symmetry : Invariant (R c) (hopping t)
  spinLocalHS : ∀ (dt : ℝ), 0 ≤ dt → ∀ (k : Fin 3) (diff : Bool) (i j : Fock.State),
      (∫ x : ℝ, exp ((hsParameter c A B dt k diff * (x : ℂ)) • Fock.observable k diff) i j
        ∂gaussianReal 0 1) =
        exp (((-dt * coupling A B k diff : ℝ) : ℂ) • (Fock.observable k diff ^ 2)) i j
  densityLocalHS_sum : ∀ (dt : ℝ), 0 ≤ dt → ∀ (i j : Fock.State),
      (∫ x : ℝ,
          exp ((densityHSParameter C E dt false * (x : ℂ)) • Fock.total Fock.number) i j
        ∂gaussianReal 0 1) =
        exp (((-dt * densityCoupling C E false : ℝ) : ℂ) • (Fock.total Fock.number ^ 2)) i j
  densityLocalHS_diff : ∀ (dt : ℝ), 0 ≤ dt → ∀ (i j : Fock.State),
      (∫ x : ℝ, exp ((densityHSParameter C E dt true * (x : ℂ)) • densityDiff) i j
        ∂gaussianReal 0 1) =
        exp (((-dt * densityCoupling C E true : ℝ) : ℂ) • (densityDiff ^ 2)) i j
  spinFactor : ∀ (n : ℕ) (dt : ℝ) (i : Fin n) (k : Fin 3) (diff : Bool) (x : ℝ),
      generator c U C E t A B dt (.aux i k diff x) = (hsParameter c A B dt k diff * x) •
        (single i i (1 : ℂ) ⊗ₖ spinBilinear k diff)
  densityFactor : ∀ (n : ℕ) (dt : ℝ) (i : Fin n) (diff : Bool) (x : ℝ),
      generator c U C E t A B dt (.dens i diff x) = (densityHSParameter C E dt diff * x) •
        (single i i (1 : ℂ) ⊗ₖ densityBilinear diff)
  nonnegative : ∀ (n : ℕ) (dt p : ℝ), 0 ≤ dt → 0 ≤ p → ∀ w : List (Term (Fin n)),
      (configurationWeight c U C E t A B dt p w).im = 0 ∧
        0 ≤ (configurationWeight c U C E t A B dt p w).re
  minors : ∀ (n : ℕ) (dt p : ℝ) (w : List (Term (Fin n))),
      configurationWeight c U C E t A B dt p w =
        p * fockTrace ((w.map (generator c U C E t A B dt)).map exp).prod

/-- The whole semantic certificate follows from the feasibility witness: the
spin side reuses the first-stage certificate at the shifted coupling
`spinU U C E`, the density side uses the real/imaginary fields of
`UVJOperators`. -/
theorem Witness.sound {c : Fin 4} {U V t : ℝ} {J A B : Axes} {C E : ℝ}
    (h : Witness c U V t J A B C E) : Certified c U V t J A B C E := by
  have hspin : Rung.Witness c (spinU U C E) t J A B := ⟨h.1, h.2.spin⟩
  have rc := Rung.Witness.sound hspin
  refine ⟨h, rewrite_interaction h.2.spin h.2.density, decomposition_eq U A B C E,
    (Rung.hopping_iff c t).mpr h.1, rc.localHS, ?_, ?_,
    fun _ => generator_aux c U C E t A B, fun _ => generator_dens c U C E t A B, ?_, ?_⟩
  · intro dt ht i j
    rw [Gaussian.hs (Fock.total Fock.number) total_number_hermitian
      (densityHSParameter C E dt false) i j,
      densityHSParameter_sq h.2.sum_nonneg h.2.diff_nonneg ht false]
  · intro dt ht i j
    rw [Gaussian.hs densityDiff densityDiff_hermitian
      (densityHSParameter C E dt true) i j,
      densityHSParameter_sq h.2.sum_nonneg h.2.diff_nonneg ht true]
  · intro n dt p _ hp w
    exact sign h.1 U C E A B dt hp w
  · intro n dt p w
    rw [fockTrace_eq_det]
    rfl

/-! ## Public pipeline and exclusion -/

/-- Existence form of the full pipeline: hopping compatibility plus `Region`
yield **some** real coefficients `A B C E` with a semantic certificate. The
signature asserts existence only — it does not name the coefficients; the
deterministic projection `q = max V (min U (-V))`, `C = (-V - q) / 4`,
`E = (-V + q) / 4` lives in `UVJCone.witness_iff` as the construction behind
the existence proof, not as part of the statement. -/
theorem certified_of_region (c : Fin 4) (U V t : ℝ) (J : Axes)
    (h : Rung.Compatible c t ∧ Region (Rung.d c) U V J) :
    ∃ A B C E, Certified c U V t J A B C E := by
  obtain ⟨A, B, C, E, hw⟩ := (witness_iff c U V t J).mpr h
  exact ⟨A, B, C, E, Witness.sound hw⟩

/-- Exact exclusion **inside the eight-square family**: if the interlayer
hopping is incompatible or the parameters fall outside `Region`, then no real
coefficients `A B C E` admit a witness. All quantified coefficients are real
(`Axes = Fin 3 → ℝ`, `C E : ℝ`); this is not an exclusion of arbitrary
particle-number preserving channels. -/
theorem excluded {c : Fin 4} {U V t : ℝ} {J : Axes}
    (h : ¬ (Rung.Compatible c t ∧ Region (Rung.d c) U V J)) :
    ¬ ∃ A B C E, Witness c U V t J A B C E := fun hx =>
  h ((witness_iff c U V t J).mp hx)

/-- The per-axis sign conditions and `V ≤ 0` are necessary for a witness
already without the parity hypothesis (`UVJCone.Fits.axis_nonneg`,
`UVJCone.Fits.v_nonpos`). -/
theorem excluded_axis_or_v {c : Fin 4} {U V t : ℝ} {J : Axes}
    (h : ¬ (∀ k, 0 ≤ Rung.d c k * J k) ∨ ¬ (V ≤ 0)) :
    ¬ ∃ A B C E, Witness c U V t J A B C E := by
  rintro ⟨A, B, C, E, hw⟩
  cases h with
  | inl h => exact h (hw.2.axis_nonneg)
  | inr h => exact h (hw.2.v_nonpos)

/-- **One direction** of the `V = 0` correspondence: a first-stage witness
yields an eight-square certificate at the unshifted coupling (through
`UVJCone.witness_zero_iff`). The converse, from
`Certified c U 0 t J A B 0 0` back to `Rung.Certified`, is not claimed here;
at the witness level the full iff is `UVJCone.witness_zero_iff`. -/
theorem certified_zero {c : Fin 4} {U t : ℝ} {J A B : Axes}
    (h : Rung.Witness c U t J A B) : Certified c U 0 t J A B 0 0 :=
  Witness.sound ((witness_zero_iff c U t J A B).mpr h)

end DQMC.UVJ
