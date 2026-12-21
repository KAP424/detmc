import Detmc.RungSymmetry

/-!
# From a local channel to a sign-free ordered word on any finite set of rungs

`kinetic` describes a real, layer- and spin-independent spatial one-body matrix
(including any chemical potential); `shift` contributes the induced U/2 number term.
The order and repetition of factors are completely free for the *sign* theorem.
The order approximating a particular Hamiltonian is a separate Trotter choice.
-/

open Matrix
open scoped Kronecker
noncomputable section

namespace DQMC.Rung

open Cone

variable {c : Fin 4} {U t : ℝ} {J A B : Axes}

/-- Coefficient of the corresponding spin square in H, not in -dt H. -/
def coupling (A B : Axes) (k : Fin 3) (diff : Bool) : ℝ :=
  if diff then -B k else A k

def amplitude (A B : Axes) (dt : ℝ) (k : Fin 3) (diff : Bool) : ℝ :=
  Real.sqrt (2 * dt * |coupling A B k diff|)

def hsParameter (c : Fin 4) (A B : Axes) (dt : ℝ) (k : Fin 3) (diff : Bool) : ℂ :=
  (amplitude A B dt k diff : ℂ) * phase c k diff

/-- `z²/2 = -dt g` is the normalization for a standard normal auxiliary field. -/
theorem Witness.hs_sq (h : Witness c U t J A B) {dt : ℝ} (ht : 0 ≤ dt)
    (k : Fin 3) (diff : Bool) :
    hsParameter c A B dt k diff ^ 2 / 2 = ((-dt * coupling A B k diff : ℝ) : ℂ) := by
  have hp := h.2.plus k
  have hm := h.2.minus k
  have hs : amplitude A B dt k diff ^ 2 = 2 * dt * |coupling A B k diff| :=
    Real.sq_sqrt (by positivity)
  rw [hsParameter, mul_pow, ← Complex.ofReal_pow, hs]
  rcases signs c k with e | e <;> rw [e] at hp hm <;> cases diff <;>
    norm_num [phase, e, coupling, Complex.I_sq] at hp hm ⊢
  all_goals first | rw [abs_of_nonneg hp] | rw [abs_of_nonneg hm]
                  | rw [abs_of_nonpos hp] | rw [abs_of_nonpos hm]
  all_goals (push_cast; ring)

/-- One entry generates one exponential. Fields are not merged across noncommuting axes. -/
inductive Term (ι : Type*) where
  | kinetic (K : Matrix ι ι ℝ)
  | shift
  | transverse
  | aux (site : ι) (k : Fin 3) (diff : Bool) (x : ℝ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def generator (c : Fin 4) (U t : ℝ) (A B : Axes) (dt : ℝ) :
    Term ι → Matrix (ι × Mode) (ι × Mode) ℂ
  | .kinetic K => (-dt) • ((K.map Complex.ofReal) ⊗ₖ (1 : Four))
  | .shift => (-dt * U / 2) • 1
  | .transverse => dt • ((1 : Matrix ι ι ℂ) ⊗ₖ hopping t)
  | .aux site k diff x => (amplitude A B dt k diff * x) •
      ((single site site (1 : ℂ)) ⊗ₖ field c k diff)

/-- The unphased spin sum/difference in the one-particle basis. -/
def spinBilinear (k : Fin 3) (diff : Bool) : Four :=
  (1 / 2 : ℝ) • ((if diff then Z else (1 : Two)) ⊗ₖ pauli k)

omit [Fintype ι] in
/-- The coefficient used in the Gaussian identity is the one in the actual generator. -/
theorem generator_aux (c : Fin 4) (U t : ℝ) (A B : Axes) (dt : ℝ)
    (i : ι) (k : Fin 3) (diff : Bool) (x : ℝ) :
    generator c U t A B dt (.aux i k diff x) =
      (hsParameter c A B dt k diff * x) •
      (single i i (1 : ℂ) ⊗ₖ spinBilinear k diff) := by
  rw [generator, field, spinBilinear, kronecker_smul, kronecker_smul, kronecker_smul,
    kronecker_smul, hsParameter]
  ext p q
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  ring

theorem generator_invariant (h : Compatible c t) (U : ℝ) (A B : Axes) (dt : ℝ) (a : Term ι) :
    Invariant ((1 : Matrix ι ι ℂ) ⊗ₖ R c) (generator c U t A B dt a) := by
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

def configurationWeight (c : Fin 4) (U t : ℝ) (A B : Axes) (dt p : ℝ) (w : List (Term ι)) :=
  weight p (w.map (generator c U t A B dt))

/-- Any ordered word, including singular `I + B` and zero prefactors. Only kinetic
compatibility is needed for the sign; `Fits` separately enforces the correct interaction. -/
theorem sign (h : Compatible c t) (U : ℝ) (A B : Axes) (dt : ℝ) {p : ℝ} (hp : 0 ≤ p)
    (w : List (Term ι)) :
    (configurationWeight c U t A B dt p w).im = 0 ∧
    0 ≤ (configurationWeight c U t A B dt p w).re := by
  apply weight_nonneg (lattice_square (m := ι) (square c)) hp
  intro M hM
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hM
  exact generator_invariant h U A B dt a

end DQMC.Rung
