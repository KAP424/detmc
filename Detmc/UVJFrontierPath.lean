import Detmc.UVJFrontierGap

/-!
# Real dissipative generators and the bilayer contraction certificate

The quadratic form defined by the symmetric involution `η` can be indefinite.
We differentiate each exponential separately and then compose the inequalities;
no joint diagonalization or normality of the product is assumed.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.Operator Kronecker
noncomputable section
namespace DQMC.UVJFrontier

section Dissipative
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Real quadratic form of a matrix. -/
def form (η : Matrix n n ℝ) (x : n → ℝ) : ℝ := x ⬝ᵥ η *ᵥ x

private def probe (x : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => form A x
    map_add' := by intros; simp only [form, add_mulVec, dotProduct_add]
    map_smul' := by intros; simp only [form, smul_mulVec, dotProduct_smul, RingHom.id_apply] }

omit [DecidableEq n] in
private theorem probe_sandwich (x : n → ℝ) (M B : Matrix n n ℝ) :
    probe x (Bᵀ * M * B) = form M (B *ᵥ x) := by
  change x ⬝ᵥ (Bᵀ * M * B) *ᵥ x = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  rfl

/-- The scalar derivative along the exponential flow. -/
theorem form_deriv (η A : Matrix n n ℝ) (x : n → ℝ) (s : ℝ) :
    HasDerivAt (fun u : ℝ => form η (exp (u • A) *ᵥ x))
      (form (Aᵀ * η + η * A) (exp (s • A) *ᵥ x)) s := by
  have hd : HasDerivAt (fun u : ℝ => (exp (u • A))ᵀ * η * exp (u • A))
      ((exp (s • A))ᵀ * (Aᵀ * η + η * A) * exp (s • A)) s := by
    have ht (t : ℝ) : exp (t • Aᵀ) = (exp (t • A))ᵀ := by
      rw [← transpose_smul, Matrix.exp_transpose]
    have feq : (fun u : ℝ => (exp (u • A))ᵀ * η * exp (u • A)) =
        (fun u : ℝ => exp (u • Aᵀ) * η * exp (u • A)) := by
      funext u; rw [ht]
    rw [feq, ← ht]
    simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc] using!
      ((hasDerivAt_exp_smul_const Aᵀ s).mul_const η).fun_mul (hasDerivAt_exp_smul_const' A s)
  rw [← probe_sandwich x (Aᵀ * η + η * A)]
  have feq : (fun u : ℝ => form η (exp (u • A) *ᵥ x)) =
      (probe x) ∘ (fun u : ℝ => (exp (u • A))ᵀ * η * exp (u • A)) := by
    funext t
    exact (probe_sandwich x η (exp (t • A))).symm
  rw [feq]
  exact (probe x).hasFDerivAt.comp_hasDerivAt s hd

/-- A PSD certificate for `Aᵀ η + η A ≤ 0`. -/
def Dissipative (η A : Matrix n n ℝ) : Prop := (-(Aᵀ * η + η * A)).PosSemidef

theorem Dissipative.contracts {η A : Matrix n n ℝ} (h : Dissipative η A)
    {s : ℝ} (hs : 0 ≤ s) (x : n → ℝ) : form η (exp (s • A) *ᵥ x) ≤ form η x := by
  have hq (v : n → ℝ) : form (Aᵀ * η + η * A) v ≤ 0 := by
    have hp := Matrix.PosSemidef.dotProduct_mulVec_nonneg h v
    rw [Matrix.neg_mulVec, dotProduct_neg] at hp
    simpa [form] using hp
  have ha := antitone_of_hasDerivAt_nonpos (form_deriv η A x) (fun _ => hq _)
  simpa using ha hs

/-- `-η` strictly decreases the form, even when η has both signs. -/
theorem regularizer_strict {η : Matrix n n ℝ} (he : η.IsSymm) (hi : η * η = 1)
    (s : ℝ) (hs : 0 < s) (x : n → ℝ) (hx : x ≠ 0) :
    form η (exp (s • -η) *ᵥ x) < form η x := by
  have hq (v : n → ℝ) (hv : v ≠ 0) : form ((-η)ᵀ * η + η * -η) v < 0 := by
    have hp : 0 < v ⬝ᵥ v := by simpa using dotProduct_star_self_pos_iff.mpr hv
    simp only [form, transpose_neg, he.eq, neg_mul, mul_neg, hi, add_mulVec, neg_mulVec,
      one_mulVec, dotProduct_add, dotProduct_neg]
    linarith
  have hn (t : ℝ) : exp (t • -η) *ᵥ x ≠ 0 := by
    intro hz
    apply hx
    apply Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp (t • -η))
    rw [hz, mulVec_zero]
  have ha := strictAnti_of_hasDerivAt_neg (form_deriv η (-η) x) (fun t => hq _ (hn t))
  simpa using ha hs

private theorem product_contracts {η : Matrix n n ℝ} {s : ℝ} (hs : 0 ≤ s)
    (as : List (Matrix n n ℝ)) (h : ∀ A ∈ as, Dissipative η A) (x : n → ℝ) :
    form η ((as.map fun A => exp (s • A)).prod *ᵥ x) ≤ form η x := by
  induction as with
  | nil => simp
  | cons A as ih =>
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]
    exact le_trans ((h A List.mem_cons_self).contracts hs _)
      (ih (fun M hm => h M (List.mem_cons_of_mem A hm)))

/-- Real contraction semigroup sign theorem, including weak contraction and
singular `1 + B`. Every hypothesis now concerns individual generators or η. -/
theorem det_nonneg_of_dissipative {η : Matrix n n ℝ} (he : η.IsSymm) (hi : η * η = 1)
    (as : List (Matrix n n ℝ)) (h : ∀ A ∈ as, Dissipative η A) :
    0 ≤ (1 + (as.map exp).prod).det := by
  let B (s : ℝ) := (as.map fun A => exp (s • A)).prod
  have hc : Continuous B := continuous_list_prod (f := fun A s => exp (s • A)) as
    fun A _ => (differentiable_exp_smul_const ℝ A).continuous
  have h0 : B 0 = 1 := by simp [B]
  have h1 : B 1 = (as.map exp).prod := by simp [B]
  rw [← h1]
  exact det_nonneg_of_path (q := form η) (fun x => by simp [form, Matrix.mulVec_neg]) hc h0
    (fun _ hs => product_contracts hs.1 as h)
    (differentiable_exp_smul_const ℝ (-η)).continuous (by simp) (regularizer_strict he hi)

omit [DecidableEq n] in
theorem dissipative_of_skew {η A : Matrix n n ℝ} (ha : Aᵀ * η + η * A = 0) (s : ℝ) :
    Dissipative η (s • A) := by
  rw [Dissipative, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
    ha, smul_zero, neg_zero]
  exact PosSemidef.zero

omit [DecidableEq n] in
theorem dissipative_of_kinetic {η H : Matrix n n ℝ} (he : η.IsSymm)
    (hp : (η * H).PosSemidef) {dt : ℝ} (ht : 0 ≤ dt) :
    Dissipative η ((-dt) • H) := by
  have hs : Hᵀ * η = η * H := by
    simpa only [conjTranspose_eq_transpose_of_trivial, transpose_mul, he.eq] using hp.isHermitian.eq
  rw [Dissipative, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hs, ← smul_add,
    neg_smul, neg_neg]
  exact (hp.add hp).smul ht

end Dissipative

namespace Gap

open Rung (Mode)

abbrev Two := Matrix (Fin 2) (Fin 2) ℝ
abbrev Four := Matrix Mode Mode ℝ

def X : Two := !![0,1; 1,0]
def Z : Two := !![1,0; 0,-1]
def iY : Two := !![0,1; -1,0]
def transverse : Four := X ⊗ₖ (1 : Two)
def metric : Four := -transverse

inductive Field where
  | densityDiff | spinDiffX | spinSumY | spinDiffZ

/-- The actual local generators with the HS phase but without the real amplitude. -/
def field : Field → Four
  | .densityDiff => Z ⊗ₖ (1 : Two)
  | .spinDiffX => (1/2 : ℝ) • (Z ⊗ₖ X)
  | .spinSumY => (1/2 : ℝ) • ((1 : Two) ⊗ₖ iY)
  | .spinDiffZ => (1/2 : ℝ) • (Z ⊗ₖ Z)

private theorem kron_transpose {m n : Type*} (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := rfl

private theorem xsymm : Xᵀ = X := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem zsymm : Zᵀ = Z := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem yskew : iYᵀ = -iY := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [iY]

private theorem xx : X * X = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [X, Matrix.one_apply]

private theorem zx : Z * X = -(X * Z) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [X, Z]

private theorem t_symm : transverseᵀ = transverse := by
  rw [transverse, kron_transpose, xsymm, transpose_one]

private theorem t_sq : transverse * transverse = 1 := by
  rw [transverse, ← mul_kronecker_mul, xx, one_mul, one_kronecker_one]

theorem metric_symm : metric.IsSymm := by
  rw [Matrix.IsSymm, metric, transpose_neg, t_symm]

theorem metric_sq : metric * metric = 1 := by
  rw [metric, neg_mul_neg, t_sq]

private theorem kron_neg_left {m n : Type*} (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext i j; simp

private theorem kron_neg_right {m n : Type*} (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext i j; simp

theorem field_skew (f : Field) : (field f)ᵀ * metric + metric * field f = 0 := by
  cases f <;>
    simp only [field, metric, transverse, transpose_smul, kron_transpose, transpose_one,
      xsymm, zsymm, yskew, Matrix.smul_mul, Matrix.mul_smul, neg_mul, mul_neg,
      ← mul_kronecker_mul, one_mul, mul_one, zx, kron_neg_left, kron_neg_right,
      neg_neg, smul_neg, add_neg_cancel]

set_option maxHeartbeats 800000 in
-- Check 4 × 16 entries, including the imaginary Pauli-Y times the HS phase.
theorem field_complex (f : Field) : (field f).map Complex.ofReal =
    match f with
    | .densityDiff => UVJ.densityBilinear true
    | .spinDiffX => Rung.spinBilinear 0 true
    | .spinSumY => Complex.I • Rung.spinBilinear 1 false
    | .spinDiffZ => Rung.spinBilinear 2 true := by
  cases f <;> ext ⟨a, i⟩ ⟨b, j⟩ <;>
    fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [field, UVJ.densityBilinear, Rung.spinBilinear, Rung.pauli,
      Rung.X, Rung.Z, X, Z, iY, Matrix.one_apply, Complex.real_smul]
  all_goals rw [mul_left_comm Complex.I]; norm_num [Complex.I_mul_I]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Lattice metric `-I ⊗ τx ⊗ I`. -/
def eta (ι : Type*) [DecidableEq ι] : Matrix (ι × Mode) (ι × Mode) ℝ :=
  (1 : Matrix ι ι ℝ) ⊗ₖ metric

omit [Fintype ι] in
theorem eta_symm : (eta ι).IsSymm := by
  rw [Matrix.IsSymm, eta, kron_transpose, transpose_one, metric_symm.eq]

theorem eta_sq : eta ι * eta ι = 1 := by
  rw [eta, ← mul_kronecker_mul, one_mul, metric_sq, one_kronecker_one]

def localField (site : ι) (f : Field) : Matrix (ι × Mode) (ι × Mode) ℝ :=
  single site site (1 : ℝ) ⊗ₖ field f

theorem local_skew (site : ι) (f : Field) :
    (localField site f)ᵀ * eta ι + eta ι * localField site f = 0 := by
  rw [localField, eta, kron_transpose, transpose_single, ← mul_kronecker_mul,
    ← mul_kronecker_mul, mul_one, one_mul, ← kronecker_add, field_skew, kronecker_zero]

/-- `K` is the already shifted spatial matrix `K∥ + (U/2 + V - μ) I`. -/
def effective (K : Matrix ι ι ℝ) (t : ℝ) : Matrix (ι × Mode) (ι × Mode) ℝ :=
  K ⊗ₖ (1 : Four) - t • ((1 : Matrix ι ι ℝ) ⊗ₖ transverse)

private theorem pos_add_one {A : Four} (hs : Aᵀ = A) (hi : A * A = 1) :
    ((1 : Four) + A).PosSemidef := by
  have hp := (posSemidef_conjTranspose_mul_self (1 + A)).smul
    (show (0 : ℝ) ≤ 1/2 by norm_num)
  rw [conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_one, hs, add_mul,
    one_mul, mul_add, mul_one, hi] at hp
  convert hp using 1
  module

/-- Two spatial PSD checks imply positivity of the full kinetic contraction.
The checked factorization uses the bonding/antibonding projectors. -/
theorem effective_pos {K : Matrix ι ι ℝ} {t : ℝ}
    (hm : (t • (1 : Matrix ι ι ℝ) - K).PosSemidef)
    (hp : (t • (1 : Matrix ι ι ℝ) + K).PosSemidef) :
    (eta ι * effective K t).PosSemidef := by
  have h₁ := hm.kronecker (pos_add_one t_symm t_sq)
  have h₂ := hp.kronecker (pos_add_one metric_symm.eq metric_sq)
  have hsum := (h₁.add h₂).smul (show (0 : ℝ) ≤ 1/2 by norm_num)
  convert hsum using 1
  rw [eta, effective, Matrix.mul_sub, Matrix.mul_smul, ← mul_kronecker_mul,
      ← mul_kronecker_mul, one_mul, mul_one, one_mul]
  simp only [metric, neg_mul, t_sq, sub_eq_add_neg,
    add_kronecker, kronecker_add, smul_kronecker, kron_neg_left, kron_neg_right]
  module

/-- Each `aux` slot stores its real Gaussian amplitude and sample together. -/
inductive Term (ι : Type*) where
  | kinetic
  | aux (site : ι) (f : Field) (sample : ℝ)

def generator (H : Matrix (ι × Mode) (ι × Mode) ℝ) (dt : ℝ) :
    Term ι → Matrix (ι × Mode) (ι × Mode) ℝ
  | .kinetic => (-dt) • H
  | .aux r f x => x • localField r f

/-- Finite words with arbitrary sites, order, repetitions and real samples. -/
theorem sign_of_kinetic {H : Matrix (ι × Mode) (ι × Mode) ℝ}
    (hH : (eta ι * H).PosSemidef) {dt : ℝ} (ht : 0 ≤ dt) (w : List (Term ι)) :
    0 ≤ (1 + ((w.map (generator H dt)).map exp).prod).det := by
  apply det_nonneg_of_dissipative eta_symm eta_sq
  intro A hA
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hA
  cases a with
  | kinetic => exact dissipative_of_kinetic eta_symm hH ht
  | aux r f x => exact dissipative_of_skew (local_skew r f) x

/-- The gap-branch sign theorem from the two spatial band-edge certificates. -/
theorem sign {K : Matrix ι ι ℝ} {t dt : ℝ}
    (hm : (t • (1 : Matrix ι ι ℝ) - K).PosSemidef)
    (hp : (t • (1 : Matrix ι ι ℝ) + K).PosSemidef)
    (ht : 0 ≤ dt) (w : List (Term ι)) :
    0 ≤ (1 + ((w.map (generator (effective K t) dt)).map exp).prod).det :=
  sign_of_kinetic (effective_pos hm hp) ht w

/-- Negative adjacency of the triangle, shifted by `λ - μ = -1` for the
example `U = 1/4, V = 1, J = (2,1,4), t = 4, μ = 17/8`. -/
def triangle : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,-1,-1; -1,0,-1; -1,-1,0] + ((1/4 : ℝ)/2 + 1 - 17/8) • 1

theorem triangle_sign {dt : ℝ} (ht : 0 ≤ dt) (w : List (Term (Fin 3))) :
    0 ≤ (1 + ((w.map (generator (effective triangle 4) dt)).map exp).prod).det := by
  refine sign ?_ ?_ ht w
  · let M : Matrix (Fin 3) (Fin 3) ℝ := !![1,1,1; 0,0,0; 0,0,0]
    have h : ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - triangle) =
        (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + Mᴴ * M := by
      apply Matrix.ext; intro i j
      rw [Matrix.add_apply, Matrix.mul_apply]
      simp only [Fin.sum_univ_succ]
      fin_cases i <;> fin_cases j <;> norm_num [triangle, M, Matrix.one_apply]
    rw [h]
    exact (PosSemidef.one.smul (show (0 : ℝ) ≤ 4 by norm_num)).add
      (posSemidef_conjTranspose_mul_self M)
  · let M : Matrix (Fin 3) (Fin 3) ℝ :=
      !![5/3,-1/3,-1/3; -1/3,5/3,-1/3; -1/3,-1/3,5/3]
    have h : ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + triangle) = Mᴴ * M := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply]
      simp only [Fin.sum_univ_succ]
      fin_cases i <;> fin_cases j <;> norm_num [triangle, M, Matrix.one_apply]
    rw [h]
    exact posSemidef_conjTranspose_mul_self M

end Gap
end DQMC.UVJFrontier
