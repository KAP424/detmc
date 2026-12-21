import Detmc.UVJRayCone
import Detmc.UVJOperators

/-!
# Computable core for the Gram-cone classification (one rung)

Complex rational matrices are represented as a pair of rational matrices
(real and imaginary parts).  The finite tables are evaluated in the Lean
kernel by `decide`; no `native_decide` trust axiom is used.
-/

open Matrix
open scoped BigOperators
noncomputable section

namespace DQMC.UVJGram

abbrev RMat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
abbrev CMat (n : ℕ) := RMat n × RMat n

/-- Product in the complexified rational matrix algebra (real part, imaginary
part). -/
def cmatMul {n : ℕ} (A B : CMat n) : CMat n :=
  (A.1 * B.1 - A.2 * B.2, A.1 * B.2 + A.2 * B.1)

def cmatAdd {n : ℕ} (A B : CMat n) : CMat n :=
  (Matrix.of fun i j => A.1 i j + B.1 i j,
   Matrix.of fun i j => A.2 i j + B.2 i j)

def cmatNeg {n : ℕ} (A : CMat n) : CMat n :=
  (Matrix.of fun i j => -A.1 i j, Matrix.of fun i j => -A.2 i j)

def cmatSub {n : ℕ} (A B : CMat n) : CMat n := cmatAdd A (cmatNeg B)

def cmatScale {n : ℕ} (q : ℚ) (A : CMat n) : CMat n :=
  (Matrix.of fun i j => q * A.1 i j, Matrix.of fun i j => q * A.2 i j)

/-- Real Frobenius inner product Re Tr(A† B) on complex rational matrices. -/
def innerQ {n : ℕ} (A B : CMat n) : ℚ :=
  ∑ i, ∑ j, (A.1 i j * B.1 i j + A.2 i j * B.2 i j)

/-! ## Pauli matrices and the 16-state CAR lift -/

abbrev R2 := RMat 2
abbrev C2 := CMat 2

def I2 : R2 := 1
def X2 : R2 := Matrix.of fun i j => if i ≠ j then (1 : ℚ) else 0
def Z2 : R2 := Matrix.of fun i j =>
  if i = j then (if i = 0 then (1 : ℚ) else -1) else 0
def Y2i : R2 := Matrix.of fun i j =>
  if i = 0 ∧ j = 1 then (-1 : ℚ) else if i = 1 ∧ j = 0 then 1 else 0

/-- Pauli basis in the order `I, X, Y, Z`. -/
def P2 : Fin 4 → C2
  | 0 => (I2, 0)
  | 1 => (X2, 0)
  | 2 => (0, Y2i)
  | 3 => (Z2, 0)

def d2 (i : Fin 4) : Fin 2 := ⟨i.val / 2, by omega⟩
def m2 (i : Fin 4) : Fin 2 := ⟨i.val % 2, by omega⟩

def kron2 (A B : C2) : CMat 4 :=
  (Matrix.of fun i j =>
      A.1 (d2 i) (d2 j) * B.1 (m2 i) (m2 j) - A.2 (d2 i) (d2 j) * B.2 (m2 i) (m2 j),
   Matrix.of fun i j =>
      A.1 (d2 i) (d2 j) * B.2 (m2 i) (m2 j) + A.2 (d2 i) (d2 j) * B.1 (m2 i) (m2 j))

def P4 (a b : Fin 4) : CMat 4 := kron2 (P2 a) (P2 b)

/-- Fermion annihilator for mode `m` on the 16-dimensional occupation basis. -/
def ann (m : Fin 4) : RMat 16 :=
  Matrix.of fun i j =>
    if Nat.testBit j.val m.val ∧
        i.val = (if Nat.testBit j.val m.val then j.val - 2 ^ m.val else j.val + 2 ^ m.val) then
      (if ((Finset.range m.val).sum fun r => if Nat.testBit j.val r then (1 : ℕ) else 0) % 2 = 1
        then (-1 : ℚ) else 1)
    else 0

/-- Number-conserving bilinear `aᵢ† aⱼ`. -/
def bil (i j : Fin 4) : RMat 16 := (ann i).transpose * ann j

/-- Second quantisation of a 4×4 matrix, real and imaginary parts separately. -/
def liftM (M : CMat 4) : CMat 16 :=
  (∑ i : Fin 4, ∑ j : Fin 4, M.1 i j • bil i j,
   ∑ i : Fin 4, ∑ j : Fin 4, M.2 i j • bil i j)

def Qab (a b : Fin 4) : CMat 16 := liftM (P4 a b)

def Q (k : Fin 16) : CMat 16 :=
  Qab ⟨k.val / 4, by omega⟩ ⟨k.val % 4, by omega⟩

def numMode (m : Fin 4) : CMat 16 := (bil m m, 0)
def n1 : CMat 16 := cmatAdd (numMode 0) (numMode 1)
def n2 : CMat 16 := cmatAdd (numMode 2) (numMode 3)
def Dq : CMat 16 := cmatAdd (cmatMul (numMode 0) (numMode 1)) (cmatMul (numMode 2) (numMode 3))
def Mq : CMat 16 := cmatMul n1 n2
def Nq : CMat 16 := liftM ((1 : RMat 4), 0)

def p1_2 : R2 := Matrix.of fun i j => if i = 0 ∧ j = 0 then (1 : ℚ) else 0
def p2_2 : R2 := Matrix.of fun i j => if i = 1 ∧ j = 1 then (1 : ℚ) else 0

def S1 (k : Fin 3) : CMat 16 :=
  liftM (kron2 (p1_2, (0 : R2)) (cmatScale (1 / 2 : ℚ) (P2 ⟨k.val + 1, by omega⟩)))
def S2 (k : Fin 3) : CMat 16 :=
  liftM (kron2 (p2_2, (0 : R2)) (cmatScale (1 / 2 : ℚ) (P2 ⟨k.val + 1, by omega⟩)))
def SSq (k : Fin 3) : CMat 16 := cmatMul (S1 k) (S2 k)

def tgtQ : Fin 6 → CMat 16
  | 0 => Nq
  | 1 => Dq
  | 2 => Mq
  | 3 => SSq 0
  | 4 => SSq 1
  | 5 => SSq 2

/-! ## Sanity checks of the rational model -/

/-! ## Bridge to `Fock.Op` -/

/-- The occupation-bit order `s₁ + 4 s₂` used by `ann`, as an equivalence to
`Fock.State = Fin 4 × Fin 4`. -/
def ketStateEquiv : Fin 16 ≃ Fock.State :=
  finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 4) (Fin 4))

def ofQFin (A : CMat 16) : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.of fun i j =>
    ((A.1 i j : ℚ) : ℂ) + ((A.2 i j : ℚ) : ℂ) * Complex.I

def toFock (A : CMat 16) : Fock.Op :=
  (Matrix.reindexRingEquiv ℂ ketStateEquiv) (ofQFin A)

theorem ofQFin_add (A B : CMat 16) :
    ofQFin (cmatAdd A B) = ofQFin A + ofQFin B := by
  ext i j
  apply Complex.ext <;> simp [ofQFin, cmatAdd, Matrix.add_apply]

theorem ofQFin_neg (A : CMat 16) : ofQFin (cmatNeg A) = -ofQFin A := by
  ext i j
  apply Complex.ext <;> simp [ofQFin, cmatNeg, Matrix.neg_apply]

theorem ofQFin_sub (A B : CMat 16) :
    ofQFin (cmatSub A B) = ofQFin A - ofQFin B := by
  simp [cmatSub, ofQFin_add, ofQFin_neg, sub_eq_add_neg]

theorem ofQFin_scale (q : ℚ) (A : CMat 16) :
    ofQFin (cmatScale q A) = (q : ℂ) • ofQFin A := by
  ext i j
  apply Complex.ext <;> simp [ofQFin, cmatScale, Matrix.smul_apply] <;> push_cast <;> ring

theorem ofQFin_mul (A B : CMat 16) :
    ofQFin (cmatMul A B) = ofQFin A * ofQFin B := by
  ext i j
  apply Complex.ext
  · simp [ofQFin, cmatMul, Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_add, add_mul, sub_eq_add_neg]
    try ring_nf
  · simp [ofQFin, cmatMul, Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_add, add_mul, sub_eq_add_neg]
    try ring_nf

theorem toFock_add (A B : CMat 16) :
    toFock (cmatAdd A B) = toFock A + toFock B := by
  rw [toFock, toFock, toFock, ofQFin_add, map_add]

theorem toFock_neg (A : CMat 16) : toFock (cmatNeg A) = -toFock A := by
  rw [toFock, toFock, ofQFin_neg, map_neg]

theorem toFock_sub (A B : CMat 16) :
    toFock (cmatSub A B) = toFock A - toFock B := by
  rw [toFock, toFock, toFock, ofQFin_sub, map_sub]

theorem toFock_mul (A B : CMat 16) :
    toFock (cmatMul A B) = toFock A * toFock B := by
  rw [toFock, toFock, toFock, ofQFin_mul, map_mul]

set_option maxHeartbeats 2000000 in
theorem toFock_Nq : toFock Nq = Fock.total Fock.number := by
  ext s t
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [toFock, ofQFin, ketStateEquiv, Nq, liftM, bil, ann, P4, kron2, P2,
      d2, m2, I2, X2, Z2, Y2i, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Fock.total, Fock.number, Fock.Local, Matrix.kronecker_apply,
      Fock.doublon, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

set_option maxHeartbeats 4000000 in
theorem toFock_Dq : toFock Dq = Fock.total Fock.doublon := by
  ext s t
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [toFock, ofQFin, ketStateEquiv, Dq, numMode, bil, ann, P4, kron2, P2,
      d2, m2, I2, X2, Z2, Y2i, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Fock.total, Fock.number, Fock.Local, Fock.doublon, Matrix.kronecker_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

set_option maxHeartbeats 4000000 in
theorem toFock_Mq : toFock Mq = UVJ.densityProduct := by
  ext s t
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [toFock, ofQFin, ketStateEquiv, Mq, n1, n2, numMode, bil, ann, P4, kron2,
      P2, d2, m2, I2, X2, Z2, Y2i, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      UVJ.densityProduct, Fock.number, Fock.Local, Matrix.kronecker_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

set_option maxHeartbeats 8000000 in
theorem toFock_S1 (k : Fin 3) : toFock (S1 k) = Fock.left k := by
  fin_cases k
  all_goals
    ext s t
    rcases s with ⟨a, b⟩
    rcases t with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [toFock, ofQFin, ketStateEquiv, S1, p1_2, p2_2, liftM, bil, ann, P4, kron2,
        P2, d2, m2, I2, X2, Z2, Y2i, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Fock.left, Fock.spin, Rung.pauli, Rung.X, Rung.Z, Fock.Local, Matrix.kronecker_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

set_option maxHeartbeats 8000000 in
theorem toFock_S2 (k : Fin 3) : toFock (S2 k) = Fock.right k := by
  fin_cases k
  all_goals
    ext s t
    rcases s with ⟨a, b⟩
    rcases t with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [toFock, ofQFin, ketStateEquiv, S2, p1_2, p2_2, liftM, bil, ann, P4, kron2,
        P2, d2, m2, I2, X2, Z2, Y2i, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Fock.right, Fock.spin, Rung.pauli, Rung.X, Rung.Z, Fock.Local, Matrix.kronecker_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

theorem toFock_SSq (k : Fin 3) :
    toFock (SSq k) = Fock.left k * Fock.right k := by
  rw [SSq, toFock_mul, toFock_S1, toFock_S2]

def tgtF : Fin 6 → Fock.Op
  | 0 => Fock.total Fock.number
  | 1 => Fock.total Fock.doublon
  | 2 => UVJ.densityProduct
  | 3 => Fock.left 0 * Fock.right 0
  | 4 => Fock.left 1 * Fock.right 1
  | 5 => Fock.left 2 * Fock.right 2

theorem toFock_tgtQ (b : Fin 6) : toFock (tgtQ b) = tgtF b := by
  fin_cases b <;> simp [tgtQ, tgtF, toFock_Nq, toFock_Dq, toFock_Mq, toFock_SSq]

def interactionF (U V : ℝ) (J : Fin 3 → ℝ) : Fock.Op :=
  U • Fock.total Fock.doublon + V • UVJ.densityProduct +
    ∑ k : Fin 3, J k • (Fock.left k * Fock.right k)

theorem interactionF_eq (U V : ℝ) (J : Fin 3 → ℝ) :
    interactionF U V J = UVJ.interaction U V J := rfl

end DQMC.UVJGram
