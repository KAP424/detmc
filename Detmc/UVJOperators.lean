import Detmc.Certificate

/-!
# UVJ local algebra: density squares, real and imaginary fields, lattice generators

Second phase: the bilayer interaction with an explicit interlayer density term,

`interaction U V J = U (D₁ + D₂) + V n₁ n₂ + ∑ₖ Jₖ S₁ₖ S₂ₖ`,

is rewritten on the 16-state rung space as

`decomposition U A B C E = Fock.decomposition (U + 2 * (C - E)) A B
  + (C - E) • N + (-C) • N² + E • L²`,

where `N = n₁ + n₂` and `L = n₁ - n₂`.  With the frozen density constraint
`V = -2 * (C + E)` the density squares expand into the interlayer product plus
`(E - C)` number and `2 * (E - C)` doublon shifts (`density_square_expand`),
so the quartic part of the rewrite is exactly the spin exchange together with
`U (D₁ + D₂) + V n₁ n₂`, and the number term carries
`numberShift U C E = U / 2 + 2 * (C - E)`.  In the solver's parametrization
`q = 2 * (E - C)` this is `U / 2 - q`, matching `spinU + q = U`.

Feasibility is kept inside the frozen first-phase interface: hypotheses are
stated directly as `Cone.Fits d (U + 2 * (C - E)) J A B`, the quantity that
`UVJCone.spinU` abbreviates.  This file is deliberately independent of
`UVJCone`.

The density squares decouple through one-particle bilinears: the sum `N` is
the identity and the difference `L` is the layer Pauli `Z ⊗ₖ 1`.  Under every
Kramers map `R c` the sum bilinear is even and the difference bilinear is odd
(`density_bilinear_even` / `density_bilinear_odd`), so the invariant field
couplings are *real* for the sum and *imaginary* for the difference — the same
parity rule that fixes the spin phases through `d c k`, but here uniform in
`c`.  This yields the density Gaussian identity (`Decouples`) and the
ordered-product invariance of every generator of the extended lattice word
(`word_invariant`), hence the configuration-weight sign theorem on any finite
lattice (`sign`).
-/

open Matrix MeasureTheory ProbabilityTheory NormedSpace
open scoped Kronecker
noncomputable section

namespace DQMC.UVJ

open Cone
open Rung

/-! ## Operators on the 16-state rung space -/

/-- Coefficient of the total number term `N` in the UVJ decomposition. -/
def numberShift (U C E : ℝ) : ℝ := U / 2 + 2 * (C - E)

/-- Interlayer density product `n₁ n₂`: the diagonal entry on a
configuration `(s₁, s₂)` is the product of the two layer occupations. -/
def densityProduct : Fock.Op := Fock.number ⊗ₖ Fock.number

/-- Regression anchors for the interlayer product: it vanishes on the
one-particle configuration `|↑, 0⟩` and equals `4` on the doubly occupied
rung `|↑↓, ↑↓⟩`. -/
theorem densityProduct_anchors :
    densityProduct (1, 0) (1, 0) = (0 : ℂ) ∧ densityProduct (3, 3) (3, 3) = (4 : ℂ) := by
  constructor
  · simp [densityProduct, Matrix.kronecker_apply, Fock.number, Matrix.diagonal_apply]
  · simp [densityProduct, Matrix.kronecker_apply, Fock.number, Matrix.diagonal_apply]
    norm_num

/-- Density difference `n₁ - n₂` between the two layers. -/
def densityDiff : Fock.Op := Fock.number ⊗ₖ (1 : Fock.Local) - (1 : Fock.Local) ⊗ₖ Fock.number

/-- Density-square channel `-C N² + E L²` with `N = n₁ + n₂`, `L = n₁ - n₂`. -/
def densitySquare (C E : ℝ) : Fock.Op :=
  (-C) • (Fock.total Fock.number * Fock.total Fock.number)
    + E • (densityDiff * densityDiff)

/-- The UVJ rung interaction: on-site repulsion `U`, interlayer density `V`,
and exchange `J`. -/
def interaction (U V : ℝ) (J : Axes) : Fock.Op :=
  U • Fock.total Fock.doublon + V • densityProduct
    + ∑ k, J k • (Fock.left k * Fock.right k)

/-- UVJ decomposition: spin squares at the shifted repulsion `U + 2 * (C - E)`,
the number shift, and the density squares. -/
def decomposition (U : ℝ) (A B : Axes) (C E : ℝ) : Fock.Op :=
  Fock.decomposition (U + 2 * (C - E)) A B
    + (C - E) • Fock.total Fock.number + densitySquare C E

set_option maxHeartbeats 800000 in
/-- The local density squares its occupation: `n² = n + 2 d`. -/
theorem number_sq : Fock.number * Fock.number = Fock.number + (2 : ℝ) • Fock.doublon := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fock.number, Fock.doublon, mul_apply, diagonal_apply, smul_apply,
      Complex.real_smul, Fin.sum_univ_succ]

private theorem kronecker_same :
    (Fock.number ⊗ₖ (1 : Fock.Local)) * (Fock.number ⊗ₖ (1 : Fock.Local))
      = (Fock.number * Fock.number) ⊗ₖ (1 : Fock.Local) := by
  rw [← mul_kronecker_mul, mul_one]

private theorem kronecker_cross₁ :
    (Fock.number ⊗ₖ (1 : Fock.Local)) * ((1 : Fock.Local) ⊗ₖ Fock.number)
      = Fock.number ⊗ₖ Fock.number := by
  rw [← mul_kronecker_mul, mul_one, one_mul]

private theorem kronecker_cross₂ :
    ((1 : Fock.Local) ⊗ₖ Fock.number) * (Fock.number ⊗ₖ (1 : Fock.Local))
      = Fock.number ⊗ₖ Fock.number := by
  rw [← mul_kronecker_mul, one_mul, mul_one]

private theorem kronecker_other :
    ((1 : Fock.Local) ⊗ₖ Fock.number) * ((1 : Fock.Local) ⊗ₖ Fock.number)
      = (1 : Fock.Local) ⊗ₖ (Fock.number * Fock.number) := by
  rw [← mul_kronecker_mul, one_mul]

set_option maxHeartbeats 800000 in
/-- The square of the total density: `N² = N + 2 (D₁ + D₂) + 2 n₁ n₂`. -/
theorem total_number_sq :
    Fock.total Fock.number * Fock.total Fock.number
      = Fock.total Fock.number + (2 : ℝ) • Fock.total Fock.doublon
        + (2 : ℝ) • densityProduct := by
  have h1 : Fock.number * Fock.number = Fock.number + (2 : ℝ) • Fock.doublon := number_sq
  simp only [Fock.total, densityProduct, add_mul, mul_add, kronecker_same, kronecker_cross₁,
    kronecker_cross₂, kronecker_other, h1, add_kronecker, kronecker_add, smul_kronecker,
    kronecker_smul]
  module

set_option maxHeartbeats 800000 in
/-- The square of the density difference: `L² = N + 2 (D₁ + D₂) - 2 n₁ n₂`. -/
theorem density_diff_sq :
    densityDiff * densityDiff
      = Fock.total Fock.number + (2 : ℝ) • Fock.total Fock.doublon
        - (2 : ℝ) • densityProduct := by
  have h1 : Fock.number * Fock.number = Fock.number + (2 : ℝ) • Fock.doublon := number_sq
  simp only [densityDiff, Fock.total, densityProduct, sub_mul, mul_sub, kronecker_same,
    kronecker_cross₁, kronecker_cross₂, kronecker_other, h1, add_kronecker, kronecker_add,
    smul_kronecker, kronecker_smul]
  module

/-- Density-square identity: the squares of `N` and `L` reduce to the
interlayer density product plus number and doublon shifts. -/
theorem density_square_expand (C E : ℝ) :
    (-C) • (Fock.total Fock.number * Fock.total Fock.number)
      + E • (densityDiff * densityDiff)
      = (E - C) • Fock.total Fock.number + (2 * (E - C)) • Fock.total Fock.doublon
        + (-2 * (C + E)) • densityProduct := by
  rw [total_number_sq, density_diff_sq]
  module

/-- Bridge with the frozen density constraint `V = -2 * (C + E)`. -/
theorem density_square_eq {C E V : ℝ} (h : -2 * (C + E) = V) :
    V • densityProduct
      = (-C) • (Fock.total Fock.number * Fock.total Fock.number)
        + E • (densityDiff * densityDiff)
        + (C - E) • Fock.total Fock.number
        + (2 * (C - E)) • Fock.total Fock.doublon := by
  rw [← h, density_square_expand]
  module

/-- The 16-state rewrite: the UVJ interaction equals the spin squares at the
shifted repulsion plus the number shift plus the density squares. -/
theorem rewrite_interaction {d J A B : Axes} {U V C E : ℝ}
    (hs : Cone.Fits d (U + 2 * (C - E)) J A B) (hd : -2 * (C + E) = V) :
    interaction U V J = decomposition U A B C E := by
  have key : interaction U V J
      = Fock.interaction (U + 2 * (C - E)) J
        + (V • densityProduct - (2 * (C - E)) • Fock.total Fock.doublon) := by
    simp only [interaction, Fock.interaction]
    module
  have hden : V • densityProduct
      = (-C) • (Fock.total Fock.number * Fock.total Fock.number)
        + E • (densityDiff * densityDiff)
        + (C - E) • Fock.total Fock.number
        + (2 * (C - E)) • Fock.total Fock.doublon := density_square_eq hd
  rw [key, Fock.rewrite_interaction hs, hden]
  simp only [decomposition, densitySquare]
  module

/-- Expanded form: the number term carries exactly `numberShift U C E`. -/
theorem decomposition_eq (U : ℝ) (A B : Axes) (C E : ℝ) :
    decomposition U A B C E
      = numberShift U C E • Fock.total Fock.number
        + ∑ k, (A k • Fock.observable k false ^ 2 - B k • Fock.observable k true ^ 2)
        + densitySquare C E := by
  have hnum : Fock.decomposition (U + 2 * (C - E)) A B
      = (U / 2 + (C - E)) • Fock.total Fock.number
        + ∑ k, (A k • Fock.observable k false ^ 2 - B k • Fock.observable k true ^ 2) := by
    simp only [Fock.decomposition]
    rw [show (U + 2 * (C - E)) / 2 = U / 2 + (C - E) from by ring]
  simp only [decomposition, hnum, numberShift]
  module

/-- At `V = 0` the interaction is the first-phase rung interaction. -/
theorem interaction_zero (U : ℝ) (J : Axes) :
    interaction U 0 J = Fock.interaction U J := by
  simp only [interaction, Fock.interaction, zero_smul, add_zero]

/-- At `C = E = 0` the decomposition is the first-phase spin decomposition. -/
theorem decomposition_zero (U : ℝ) (A B : Axes) :
    decomposition U A B 0 0 = Fock.decomposition U A B := by
  simp only [decomposition, densitySquare, densityDiff, densityProduct, neg_zero, zero_smul,
    smul_zero, zero_sub, mul_zero, add_zero, zero_add]

/-! ## Density Hubbard-Stratonovich fields -/

/-- Coefficient of the density square in the interaction (in `H`): `-C` for
the sum `N`, `E` for the difference `L`. -/
def densityCoupling (C E : ℝ) : Bool → ℝ
  | false => -C
  | true => E

/-- Gaussian amplitude of the density field. -/
def densityAmplitude (C E : ℝ) (dt : ℝ) (diff : Bool) : ℝ :=
  Real.sqrt (2 * dt * |densityCoupling C E diff|)

/-- One-particle density bilinear: the identity for the sum `N`, the layer
Pauli `Z ⊗ₖ 1` for the difference `L`. -/
def densityBilinear : Bool → Rung.Four
  | false => (1 : Rung.Four)
  | true => Rung.Z ⊗ₖ (1 : Rung.Two)

/-- Invariant field coupling: real for the sum, imaginary for the difference.
Unlike the spin field it does not depend on the Kramers index `c`. -/
def densityField (C E : ℝ) (dt : ℝ) : Bool → Rung.Four
  | false => (1 : ℂ) • densityBilinear false
  | true => Complex.I • densityBilinear true

/-- Complex HS parameter: amplitude times the invariant phase. -/
def densityHSParameter (C E : ℝ) (dt : ℝ) : Bool → ℂ
  | false => (densityAmplitude C E dt false : ℂ)
  | true => (densityAmplitude C E dt true : ℂ) * Complex.I

private theorem star_one_c : star (1 : ℂ) = 1 := by simp

private theorem star_I : star (Complex.I : ℂ) = -Complex.I := by
  simp [Complex.conj_I]

/-- The sum field is real. -/
theorem densityHSParameter_real (C E dt : ℝ) :
    star (densityHSParameter C E dt false) = densityHSParameter C E dt false := by
  show star (densityAmplitude C E dt false : ℂ) = (densityAmplitude C E dt false : ℂ)
  simp [Complex.star_def, Complex.conj_ofReal]

/-- The difference field is imaginary. -/
theorem densityHSParameter_imag (C E dt : ℝ) :
    star (densityHSParameter C E dt true) = -densityHSParameter C E dt true := by
  show star ((densityAmplitude C E dt true : ℂ) * Complex.I)
      = -((densityAmplitude C E dt true : ℂ) * Complex.I)
  rw [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Gaussian normalization `z² / 2 = -dt * coupling`: the real field squares
to the `-C` sum channel, the imaginary field to the `E` difference channel. -/
theorem densityHSParameter_sq {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) {dt : ℝ} (ht : 0 ≤ dt)
    (diff : Bool) :
    densityHSParameter C E dt diff ^ 2 / 2 = ((-dt * densityCoupling C E diff : ℝ) : ℂ) := by
  have hamp : densityAmplitude C E dt diff ^ 2 = 2 * dt * |densityCoupling C E diff| :=
    Real.sq_sqrt (by positivity)
  cases diff
  · show (densityAmplitude C E dt false : ℂ) ^ 2 / 2
        = ((-dt * densityCoupling C E false : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, hamp, show densityCoupling C E false = -C from rfl,
      abs_of_nonpos (neg_nonpos.mpr hC)]
    push_cast
    ring
  · show ((densityAmplitude C E dt true : ℂ) * Complex.I) ^ 2 / 2
        = ((-dt * densityCoupling C E true : ℝ) : ℂ)
    rw [mul_pow, ← Complex.ofReal_pow, hamp, Complex.I_sq,
      show densityCoupling C E true = E from rfl, abs_of_nonneg hE]
    push_cast
    ring

/-- Density Gaussian identity, the density analogue of `Rung.Decouples`. -/
def Decouples (C E : ℝ) : Prop :=
  ∀ (dt : ℝ), 0 ≤ dt → ∀ (diff : Bool) (n : Type) [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ), H.IsHermitian → ∀ i j,
    (∫ x : ℝ, exp ((densityHSParameter C E dt diff * (x : ℂ)) • H) i j
      ∂gaussianReal 0 1) =
      exp (((-dt * densityCoupling C E diff : ℝ) : ℂ) • (H ^ 2)) i j

/-- For `C, E ≥ 0` the density Gaussian identity holds for every Hermitian
one-particle matrix. -/
theorem decouples_of_nonneg {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) : Decouples C E := by
  intro dt ht diff n _ _ H hh i j
  rw [Gaussian.hs H hh, densityHSParameter_sq hC hE ht diff]

/-! ## Parity of the density fields -/

section Parity

variable {n : Type*} [Fintype n]

private theorem bar_Z : bar Rung.Z = Rung.Z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bar, Rung.Z]

set_option maxHeartbeats 800000 in
private theorem layer_anticommute (c : Fin 4) :
    Rung.layer c * Rung.Z = (-1 : ℂ) • (Rung.Z * Rung.layer c) := by
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    norm_num [Rung.layer, Rung.X, Rung.iY, Rung.Z, mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Complex.I_mul_I, Complex.real_smul]

/-- Invariance is preserved under complex scalars fixed by conjugation: an
even bilinear carries a real field. -/
theorem invariant_smul_real {R M : Matrix n n ℂ} {z : ℂ} (hz : star z = z)
    (ha : Invariant R M) : Invariant R (z • M) := by
  have hb : bar (z • M) = star z • bar M := by
    ext i j
    simp [bar]
  unfold Invariant at ha ⊢
  rw [hb, hz, mul_smul_comm, ha, smul_mul_assoc]

/-- Invariance is preserved under purely imaginary complex scalars: an odd
bilinear, whose conjugate image is its negative, carries an imaginary field. -/
theorem invariant_smul_imag {R M : Matrix n n ℂ} {z : ℂ} (hz : star z = -z)
    (ha : R * bar M = (-1 : ℂ) • (M * R)) : Invariant R (z • M) := by
  have hb : bar (z • M) = star z • bar M := by
    ext i j
    simp [bar]
  have hz' : (-z) * (-1 : ℂ) = z := by ring
  unfold Invariant
  rw [hb, hz, mul_smul_comm, ha, smul_smul, hz', smul_mul_assoc]

/-- The sum bilinear (the identity) is even under every Kramers map. -/
theorem density_bilinear_even (c : Fin 4) :
    R c * bar (densityBilinear false) = densityBilinear false * R c := by
  show R c * bar (1 : Rung.Four) = (1 : Rung.Four) * R c
  simp [bar_one, mul_one, one_mul]

set_option maxHeartbeats 800000 in
/-- The difference bilinear `Z ⊗ₖ 1` is odd under every Kramers map: each
layer matrix anticommutes with the layer Pauli `Z`. -/
theorem density_bilinear_odd (c : Fin 4) :
    R c * bar (densityBilinear true) = (-1 : ℂ) • (densityBilinear true * R c) := by
  show R c * bar (Rung.Z ⊗ₖ (1 : Rung.Two))
      = (-1 : ℂ) • ((Rung.Z ⊗ₖ (1 : Rung.Two)) * R c)
  rw [bar_kron, bar_Z, bar_one, R, ← mul_kronecker_mul, mul_one, layer_anticommute,
    smul_kronecker,
    ← mul_kronecker_mul, one_mul]

/-- The density field couplings are Kramers-invariant for every `c`: the real
field on the even sum and the imaginary field on the odd difference. -/
theorem density_field_invariant (c : Fin 4) (C E : ℝ) (dt : ℝ) (diff : Bool) :
    Invariant (R c) (densityField C E dt diff) := by
  cases diff
  · exact invariant_smul_real star_one_c (density_bilinear_even c)
  · exact invariant_smul_imag star_I (density_bilinear_odd c)

end Parity

/-! ## Lattice lifting -/

/-- One imaginary-time factor: the UVJ word extends the first-phase spin word
by density auxiliary fields. -/
inductive Term (ι : Type*) where
  | kinetic (K : Matrix ι ι ℝ)
  | shift
  | transverse
  | aux (site : ι) (k : Fin 3) (diff : Bool) (x : ℝ)
  | dens (site : ι) (diff : Bool) (x : ℝ)

section Lattice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The UVJ lattice generator: kinetic, number shift, transverse hopping,
spin auxiliary fields, and density auxiliary fields. -/
def generator (c : Fin 4) (U C E t : ℝ) (A B : Axes) (dt : ℝ) :
    Term ι → Matrix (ι × Mode) (ι × Mode) ℂ
  | .kinetic K => (-dt) • ((K.map Complex.ofReal) ⊗ₖ (1 : Four))
  | .shift => (-dt * numberShift U C E) • 1
  | .transverse => dt • ((1 : Matrix ι ι ℂ) ⊗ₖ hopping t)
  | .aux site k diff x => (amplitude A B dt k diff * x) •
      ((single site site (1 : ℂ)) ⊗ₖ field c k diff)
  | .dens site diff x => (densityAmplitude C E dt diff * x) •
      ((single site site (1 : ℂ)) ⊗ₖ densityField C E dt diff)

/-- The density generator entry in the form used by the Gaussian identity. -/
theorem generator_dens (c : Fin 4) (U C E t : ℝ) (A B : Axes) (dt : ℝ)
    (i : ι) (diff : Bool) (x : ℝ) :
    generator c U C E t A B dt (.dens i diff x) =
      (densityHSParameter C E dt diff * x) •
        ((single i i (1 : ℂ)) ⊗ₖ densityBilinear diff) := by
  cases diff
  · rw [generator, densityField, densityHSParameter, one_smul]
    ext p q
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  · rw [generator, densityField, densityHSParameter]
    ext p q
    simp only [Matrix.smul_apply, Matrix.kronecker_smul, Complex.real_smul, smul_eq_mul,
      Complex.ofReal_mul]
    ring

/-- Every generator intertwines the lattice Kramers operator: kinetic, shift
and transverse terms are real or compatible with the hopping restriction, the
spin fields by `Rung.field_invariant`, the density fields by the parity
lemmas above. -/
theorem generator_invariant (h : Compatible c t) (U C E : ℝ) (A B : Axes) (dt : ℝ)
    (a : Term ι) :
    Invariant ((1 : Matrix ι ι ℂ) ⊗ₖ R c) (generator c U C E t A B dt a) := by
  cases a with
  | kinetic K =>
    apply Invariant.scale
    apply (Invariant.one _).lift
    ext i j; simp [bar]
  | shift => exact (Invariant.one _).scale _
  | transverse => exact ((hopping_invariant h).lift _ bar_one).scale _
  | aux i k diff x =>
    apply Invariant.scale
    apply (field_invariant c k diff).lift
    ext a b; simp [bar, single_apply]
  | dens i diff x =>
    apply Invariant.scale
    apply (density_field_invariant c C E dt diff).lift
    ext a b; simp [bar, single_apply]

/-- Ordered-product invariant: the product of the exponentiated generators of
any UVJ word intertwines the lattice Kramers operator. -/
theorem word_invariant (h : Compatible c t) (U C E : ℝ) (A B : Axes) (dt : ℝ)
    (w : List (Term ι)) :
    Invariant ((1 : Matrix ι ι ℂ) ⊗ₖ R c)
      ((w.map (generator c U C E t A B dt)).map exp).prod := by
  apply Invariant.product
  intro M hM
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hM
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hg
  exact (generator_invariant h U C E A B dt a).exponential

/-- The configuration weight of any ordered UVJ word. -/
def configurationWeight (c : Fin 4) (U C E t : ℝ) (A B : Axes) (dt p : ℝ)
    (w : List (Term ι)) :=
  weight p (w.map (generator c U C E t A B dt))

/-- Sign theorem for the UVJ word on any finite lattice: every configuration
weight is real and nonnegative. Only kinetic compatibility enters; `C` and
`E` are arbitrary reals. -/
theorem sign (h : Compatible c t) (U C E : ℝ) (A B : Axes) (dt : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w : List (Term ι)) :
    (configurationWeight c U C E t A B dt p w).im = 0 ∧
      0 ≤ (configurationWeight c U C E t A B dt p w).re := by
  apply weight_nonneg (lattice_square (m := ι) (square c)) hp
  intro M hM
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hM
  exact generator_invariant h U C E A B dt a

end Lattice

end DQMC.UVJ
