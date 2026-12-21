import Detmc.Bilayer
import Detmc.Gauge
import Detmc.Gaussian
import Detmc.Trace

/-!
# Semantic consequences checked for every generated positive certificate

HS integration is a separate identity for each Hermitian square. The determinant
conclusion concerns arbitrary products of the corresponding one-particle factors.
Neither assertion assumes that the six squares commute.
-/

open Matrix MeasureTheory ProbabilityTheory NormedSpace
open scoped Kronecker
noncomputable section

namespace DQMC.Rung
open Cone

/-- Single-square Gaussian HS identity for the exact parameter used by the solver. -/
def Decouples (c : Fin 4) (A B : Axes) : Prop :=
  ∀ (dt : ℝ), 0 ≤ dt → ∀ (k : Fin 3) (diff : Bool) (n : Type) [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ), H.IsHermitian → ∀ i j,
    (∫ x : ℝ, exp ((hsParameter c A B dt k diff * (x : ℂ)) • H) i j ∂gaussianReal 0 1) =
      exp (((-dt * coupling A B k diff : ℝ) : ℂ) • (H ^ 2)) i j

/-- Each component contains the actual model parameters, not a numerical tolerance. -/
structure Certified (c : Fin 4) (U t : ℝ) (J A B : Axes) : Prop where
  fits : Witness c U t J A B
  rewrite : Fock.interaction U J = Fock.decomposition U A B
  symmetry : Invariant (R c) (hopping t)
  representative : Fock.gauge c * Fock.interaction U J * (Fock.gauge c)ᴴ =
    Fock.interaction U (fun k => |J k|)
  gaussian : Decouples c A B
  localHS : ∀ (dt : ℝ), 0 ≤ dt → ∀ (k : Fin 3) (diff : Bool) (i j : Fock.State),
    (∫ x : ℝ, exp ((hsParameter c A B dt k diff * (x : ℂ)) • Fock.observable k diff) i j
      ∂gaussianReal 0 1) =
      exp (((-dt * coupling A B k diff : ℝ) : ℂ) • (Fock.observable k diff ^ 2)) i j
  factor : ∀ (n : ℕ) (dt : ℝ) (i : Fin n) (k : Fin 3) (diff : Bool) (x : ℝ),
    generator c U t A B dt (.aux i k diff x) = (hsParameter c A B dt k diff * x) •
      (single i i (1 : ℂ) ⊗ₖ spinBilinear k diff)
  nonnegative : ∀ (n : ℕ) (dt p : ℝ), 0 ≤ dt → 0 ≤ p → ∀ w : List (Term (Fin n)),
    (configurationWeight c U t A B dt p w).im = 0 ∧
      0 ≤ (configurationWeight c U t A B dt p w).re
  minors : ∀ (n : ℕ) (dt p : ℝ) (w : List (Term (Fin n))),
    configurationWeight c U t A B dt p w =
      p * fockTrace ((w.map (generator c U t A B dt)).map exp).prod

theorem Witness.sound {c : Fin 4} {U t : ℝ} {J A B : Axes} (h : Witness c U t J A B) :
    Certified c U t J A B := by
  have hs : Decouples c A B := by
    intro dt ht k diff n _ _ H hh i j
    rw [Gaussian.hs H hh, h.hs_sq ht]
  refine ⟨h, Fock.rewrite_interaction h.2, (hopping_iff c t).mpr h.1, Fock.representative h, hs, ?_,
    fun _ => generator_aux c U t A B, ?_, ?_⟩
  · intro dt ht k diff
    exact hs dt ht k diff _ _ (Fock.hermitian k diff)
  · intro n dt p _ hp w
    exact sign h.1 U A B dt hp w
  · intro n dt p w
    rw [fockTrace_eq_det]
    rfl

end DQMC.Rung
