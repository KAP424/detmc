import Detmc.Cone
import Detmc.Propagation

/-!
# Four layer-exchanging Kramers structures

Order: (layer, spin), `1↑, 1↓, 2↑, 2↓`. K is complex conjugation.
`R K` sends `S₁ₖ` to `-dₖ S₂ₖ`; the sum is odd if d = +1, the difference if d = -1.
The factor of i on an odd bilinear is essential: R K is anti-linear.
-/

open Matrix Complex
open scoped Kronecker
noncomputable section
namespace DQMC.Rung

abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
abbrev Mode := Fin 2 × Fin 2
abbrev Four := Matrix Mode Mode ℂ

def X : Two := !![0, 1; 1, 0]
def Z : Two := !![1, 0; 0, -1]
def iY : Two := !![0, 1; -1, 0]
def pauli : Fin 3 → Two := ![X, !![0, -I; I, 0], Z]
def layer : Fin 4 → Two := ![X, iY, iY, iY]
def spin : Fin 4 → Two := ![iY, Z, 1, X]
def R (c : Fin 4) : Four := layer c ⊗ₖ spin c
def d : Fin 4 → Cone.Axes := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

theorem signs (c : Fin 4) (k : Fin 3) : d c k = 1 ∨ d c k = -1 := by
  fin_cases c <;> fin_cases k <;> simp [d]

/-- Admit a real interlayer hopping only when it respects this layer action. -/
def Compatible (c : Fin 4) (t : ℝ) : Prop := c = 0 ∨ t = 0

def Witness (c : Fin 4) (U t : ℝ) (J A B : Cone.Axes) : Prop :=
  Compatible c t ∧ Cone.Fits (d c) U J A B

theorem witness_iff (c : Fin 4) (U t : ℝ) (J : Cone.Axes) :
    (∃ A B, Witness c U t J A B) ↔ Compatible c t ∧ Cone.Region (d c) U J := by
  rw [← Cone.exists_iff (signs c)]
  unfold Witness
  exact ⟨fun ⟨a, b, h, f⟩ => ⟨h, a, b, f⟩, fun ⟨h, a, b, f⟩ => ⟨a, b, h, f⟩⟩

private theorem layer_sq (c : Fin 4) :
    layer c * bar (layer c) = (if c = 0 then 1 else (-1 : ℝ)) • (1 : Two) := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [layer, X, iY, Matrix.mul_apply, Fin.sum_univ_two, bar, Matrix.one_apply]

private theorem spin_sq (c : Fin 4) :
    spin c * bar (spin c) = (if c = 0 then -1 else (1 : ℝ)) • (1 : Two) := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spin, X, Z, iY, Matrix.mul_apply, Fin.sum_univ_two, bar, Matrix.one_apply]

theorem square (c : Fin 4) : R c * bar (R c) = -1 := by
  rw [R, bar_kron, ← mul_kronecker_mul, layer_sq, spin_sq, smul_kronecker, kronecker_smul,
    one_kronecker_one]
  split <;> simp

def hopping (t : ℝ) : Four := t • (X ⊗ₖ (1 : Two))

theorem hopping_invariant {c : Fin 4} {t : ℝ} (h : Compatible c t) :
    Invariant (R c) (hopping t) := by
  rcases h with rfl | rfl
  · apply Invariant.scale
    have hx : bar X = X := by ext i j; fin_cases i <;> fin_cases j <;> simp [bar, X]
    rw [Invariant, R, bar_kron, bar_one, hx, ← mul_kronecker_mul, ← mul_kronecker_mul,
      one_mul, mul_one]
    rfl
  · simp [Invariant, hopping, bar]

/-- For these four matrices the hopping restriction is necessary as well as sufficient. -/
theorem hopping_iff (c : Fin 4) (t : ℝ) : Invariant (R c) (hopping t) ↔ Compatible c t := by
  refine ⟨fun h => ?_, hopping_invariant⟩
  by_cases hc : c = 0
  · exact Or.inl hc
  right
  have entry := congrArg (fun M : Four => (M (0, 0) (0, if c = 3 then 1 else 0)).re) h
  fin_cases c
  · exact (hc rfl).elim
  all_goals
    have he : t = -t := by
      simpa [R, layer, spin, X, Z, iY, hopping, bar, Matrix.mul_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply, Complex.real_smul] using entry
    linarith

/-- `diff = false` is the sum, `true` the difference. -/
def phase (c : Fin 4) (k : Fin 3) (diff : Bool) : ℂ :=
  if d c k = 1 then (if diff then 1 else I) else (if diff then I else 1)

def field (c : Fin 4) (k : Fin 3) (diff : Bool) : Four :=
  (1 / 2 : ℝ) • ((if diff then Z else (1 : Two)) ⊗ₖ (phase c k diff • pauli k))

private theorem flip (c : Fin 4) : layer c * bar Z = (-1 : ℝ) • (Z * layer c) := by
  fin_cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [layer, X, iY, Z, Matrix.mul_apply, Fin.sum_univ_two, bar]

set_option maxHeartbeats 1200000 in
-- The 24 cases of `fin_cases c <;> fin_cases k <;> cases diff` each need a full
-- 2x2 entrywise `norm_num` on complex matrices, exceeding the default heartbeat budget.
private theorem spin_phase (c : Fin 4) (k : Fin 3) (diff : Bool) :
    spin c * bar (phase c k diff • pauli k) =
      (if diff then -1 else (1 : ℝ)) • ((phase c k diff • pauli k) * spin c) := by
  fin_cases c <;> fin_cases k <;> cases diff <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [phase, d, spin, pauli, X, iY, Z, bar, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I]

theorem field_invariant (c : Fin 4) (k : Fin 3) (diff : Bool) :
    Invariant (R c) (field c k diff) := by
  apply Invariant.scale
  rw [Invariant, R, bar_kron, ← mul_kronecker_mul, ← mul_kronecker_mul, spin_phase]
  cases diff
  · simp [bar_one]
  · simp only [↓reduceIte, flip]
    rw [smul_kronecker, kronecker_smul]
    simp

end DQMC.Rung
