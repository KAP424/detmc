import Detmc.UVJRayCone

/-!
# Gram cone of arbitrary same-parity Hubbard-Stratonovich channels (one rung)

This module formalizes the third-stage local classification.  The computable
core uses complex rational matrices represented as a pair of rational
matrices.  All finite pairing tables are checked by `native_decide`; the
statements are then transported to `Fock.Op` / `UVJ.interaction`.
-/

open Matrix
open scoped BigOperators
noncomputable section

namespace DQMC.UVJGram

abbrev RMat (n : 鈩? := Matrix (Fin n) (Fin n) 鈩?abbrev CMat (n : 鈩? := RMat n 脳 RMat n

/-- Product in the complexified rational matrix algebra (real part, imaginary
part). -/
def cmatMul {n : 鈩晑 (A B : CMat n) : CMat n :=
  (A.1 * B.1 - A.2 * B.2, A.1 * B.2 + A.2 * B.1)

def cmatAdd {n : 鈩晑 (A B : CMat n) : CMat n :=
  (Matrix.of fun i j => A.1 i j + B.1 i j,
   Matrix.of fun i j => A.2 i j + B.2 i j)

def cmatNeg {n : 鈩晑 (A : CMat n) : CMat n :=
  (Matrix.of fun i j => -A.1 i j, Matrix.of fun i j => -A.2 i j)

def cmatSub {n : 鈩晑 (A B : CMat n) : CMat n := cmatAdd A (cmatNeg B)

def cmatScale {n : 鈩晑 (q : 鈩? (A : CMat n) : CMat n :=
  (Matrix.of fun i j => q * A.1 i j, Matrix.of fun i j => q * A.2 i j)

def cmatZero (n : 鈩? : CMat n := (0, 0)

/-- Real Frobenius inner product Re Tr(A鈥?B) on complex rational matrices. -/
def innerQ {n : 鈩晑 (A B : CMat n) : 鈩?:=
  鈭?i, 鈭?j, (A.1 i j * B.1 i j + A.2 i j * B.2 i j)

/-! ## Pauli matrices and the 16-state CAR lift -/

abbrev R2 := RMat 2
abbrev C2 := CMat 2

def I2 : R2 := 1
def X2 : R2 := Matrix.of fun i j => if i 鈮?j then (1 : 鈩? else 0
def Z2 : R2 := Matrix.of fun i j =>
  if i = j then (if i = 0 then (1 : 鈩? else -1) else 0
def Y2i : R2 := Matrix.of fun i j =>
  if i = 0 鈭?j = 1 then (-1 : 鈩? else if i = 1 鈭?j = 0 then 1 else 0

/-- Pauli basis in the order `I, X, Y, Z`. -/
def P2 : Fin 4 鈫?C2
  | 0 => (I2, 0)
  | 1 => (X2, 0)
  | 2 => (0, Y2i)
  | 3 => (Z2, 0)

def d2 (i : Fin 4) : Fin 2 := 鉄╥.val / 2, by omega鉄?def m2 (i : Fin 4) : Fin 2 := 鉄╥.val % 2, by omega鉄?
def kron2 (A B : C2) : CMat 4 :=
  (Matrix.of fun i j =>
      A.1 (d2 i) (d2 j) * B.1 (m2 i) (m2 j) - A.2 (d2 i) (d2 j) * B.2 (m2 i) (m2 j),
   Matrix.of fun i j =>
      A.1 (d2 i) (d2 j) * B.2 (m2 i) (m2 j) + A.2 (d2 i) (d2 j) * B.1 (m2 i) (m2 j))

def P4 (a b : Fin 4) : CMat 4 := kron2 (P2 a) (P2 b)

/-- Fermion annihilator for mode `m` on the 16-dimensional occupation basis. -/
def ann (m : Fin 4) : RMat 16 :=
  Matrix.of fun i j =>
    if Nat.testBit j.val m.val 鈭?        i.val = (if Nat.testBit j.val m.val then j.val - 2 ^ m.val else j.val + 2 ^ m.val) then
      (if ((Finset.range m.val).sum fun r => if Nat.testBit j.val r then (1 : 鈩? else 0) % 2 = 1
        then (-1 : 鈩? else 1)
    else 0

/-- Number-conserving bilinear `a岬⑩€?a獗糮. -/
def bil (i j : Fin 4) : RMat 16 := (ann i).transpose * ann j

/-- Second quantisation of a 4脳4 matrix, real and imaginary parts separately. -/
def liftM (M : CMat 4) : CMat 16 :=
  (鈭?i : Fin 4, 鈭?j : Fin 4, M.1 i j 鈥?bil i j,
   鈭?i : Fin 4, 鈭?j : Fin 4, M.2 i j 鈥?bil i j)

def Qab (a b : Fin 4) : CMat 16 := liftM (P4 a b)

def Q (k : Fin 16) : CMat 16 :=
  Qab 鉄╧.val / 4, by omega鉄?鉄╧.val % 4, by omega鉄?
def numMode (m : Fin 4) : CMat 16 := (bil m m, 0)
def n1 : CMat 16 := cmatAdd (numMode 0) (numMode 1)
def n2 : CMat 16 := cmatAdd (numMode 2) (numMode 3)
def Dq : CMat 16 := cmatAdd (cmatMul (numMode 0) (numMode 1)) (cmatMul (numMode 2) (numMode 3))
def Mq : CMat 16 := cmatMul n1 n2
def Nq : CMat 16 := liftM ((1 : RMat 4), 0)

def p1_2 : R2 := Matrix.of fun i j => if i = 0 鈭?j = 0 then (1 : 鈩? else 0
def p2_2 : R2 := Matrix.of fun i j => if i = 1 鈭?j = 1 then (1 : 鈩? else 0

def S1 (k : Fin 3) : CMat 16 :=
  liftM (kron2 (p1_2, (0 : R2)) (cmatScale (1 / 2 : 鈩? (P2 鉄╧.val + 1, by omega鉄?))
def S2 (k : Fin 3) : CMat 16 :=
  liftM (kron2 (p2_2, (0 : R2)) (cmatScale (1 / 2 : 鈩? (P2 鉄╧.val + 1, by omega鉄?))
def SSq (k : Fin 3) : CMat 16 := cmatMul (S1 k) (S2 k)

def tgtQ : Fin 6 鈫?CMat 16
  | 0 => Nq
  | 1 => Dq
  | 2 => Mq
  | 3 => SSq 0
  | 4 => SSq 1
  | 5 => SSq 2

/-! ## Sanity checks of the rational model -/

set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 0) (tgtQ 0) = 80 := by decide
set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 0) (tgtQ 1) = 24 := by decide
set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 0) (tgtQ 2) = 48 := by decide
set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 1) (tgtQ 1) = 10 := by decide
set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 1) (tgtQ 2) = 16 := by decide
set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 2) (tgtQ 2) = 36 := by decide
set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 3) (tgtQ 3) = 1 / 4 := by decide
set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 4) (tgtQ 4) = 1 / 4 := by decide
set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 5) (tgtQ 5) = 1 / 4 := by decide

/-! ## Bridge to `Fock.Op` -/

/-- The occupation-bit order `s₁ + 4 s₂` used by `ann`, as an equivalence to
`Fock.State = Fin 4 × Fin 4`. -/
def ketStateEquiv : Fin 16 ≃ Fock.State :=
  finProdFinEquiv.symm.trans (Equiv.prodComm (Fin 4) (Fin 4))

def ofQFin (A : CMat 16) : Matrix (Fin 16) (Fin 16) ℂ :=
  Matrix.of fun i j =>
    ((A.1 i j : ℚ) : ℂ) + ((A.2 i j : ℚ) : ℂ) * Complex.I

def toFock (A : CMat 16) : Fock.Op :=
  (Matrix.reindexAlgEquiv ℂ ℂ ketStateEquiv) (ofQFin A)

theorem ofQFin_add (A B : CMat 16) :
    ofQFin (cmatAdd A B) = ofQFin A + ofQFin B := by
  ext i j
  apply Complex.ext <;> simp [ofQFin, cmatAdd, Matrix.add_apply]

theorem ofQFin_neg (A : CMat 16) : ofQFin (cmatNeg A) = -ofQFin A := by
  ext i j
  apply Complex.ext <;> simp [ofQFin, cmatNeg, Matrix.neg_apply]

theorem ofQFin_sub (A B : CMat 16) :
    ofQFin (cmatSub A B) = ofQFin A - ofQFin B := by
  simp [cmatSub, ofQFin_add, ofQFin_neg]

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
    ring_nf
  · simp [ofQFin, cmatMul, Matrix.mul_apply, Complex.mul_re, Complex.mul_im,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
      mul_add, add_mul, sub_eq_add_neg]
    ring_nf

theorem toFock_add (A B : CMat 16) :
    toFock (cmatAdd A B) = toFock A + toFock B := by
  rw [toFock, toFock, toFock, map_add, ofQFin_add]

theorem toFock_neg (A : CMat 16) : toFock (cmatNeg A) = -toFock A := by
  rw [toFock, toFock, map_neg, ofQFin_neg]

theorem toFock_sub (A B : CMat 16) :
    toFock (cmatSub A B) = toFock A - toFock B := by
  rw [toFock, toFock, toFock, map_sub, ofQFin_sub]

theorem toFock_scale (q : ℚ) (A : CMat 16) :
    toFock (cmatScale q A) = (q : ℂ) • toFock A := by
  rw [toFock, toFock, map_smul, ofQFin_scale]
  norm_num

theorem toFock_mul (A B : CMat 16) :
    toFock (cmatMul A B) = toFock A * toFock B := by
  rw [toFock, toFock, toFock, map_mul, ofQFin_mul]

set_option maxHeartbeats 2000000 in
theorem toFock_Nq : toFock Nq = Fock.total Fock.number := by
  ext s t
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [toFock, ofQFin, ketStateEquiv, Nq, liftM, bil, ann, P4, kron2, P2,
      d2, m2, I2, X2, Z2, Y2i, Matrix.reindex_apply, Matrix.submatrix_apply,
      Fock.total, Fock.number, Fock.Local, Matrix.kronecker_apply,
      Fock.doublon, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

set_option maxHeartbeats 4000000 in
theorem toFock_Dq : toFock Dq = Fock.total Fock.doublon := by
  ext s t
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [toFock, ofQFin, ketStateEquiv, Dq, numMode, bil, ann, P4, kron2, P2,
      d2, m2, I2, X2, Z2, Y2i, Matrix.reindex_apply, Matrix.submatrix_apply,
      Fock.total, Fock.number, Fock.Local, Fock.doublon, Matrix.kronecker_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

set_option maxHeartbeats 4000000 in
theorem toFock_Mq : toFock Mq = UVJ.densityProduct := by
  ext s t
  rcases s with ⟨a, b⟩
  rcases t with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [toFock, ofQFin, ketStateEquiv, Mq, n1, n2, numMode, bil, ann, P4, kron2,
      P2, d2, m2, I2, X2, Z2, Y2i, Matrix.reindex_apply, Matrix.submatrix_apply,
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
        P2, d2, m2, I2, X2, Z2, Y2i, Matrix.reindex_apply, Matrix.submatrix_apply,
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
        P2, d2, m2, I2, X2, Z2, Y2i, Matrix.reindex_apply, Matrix.submatrix_apply,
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


set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 0) (cmatMul (Q 0) (Q 0)) = 32 := by decide
set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 0) (cmatAdd (cmatMul (Q 0) (Q 4)) (cmatMul (Q 4) (Q 0))) = 64 := by decide
set_option maxHeartbeats 4000000 in
example : innerQ (tgtQ 3) (cmatMul (Q 0) (Q 0)) = 16 := by decide
def plusLab : Fin 6 → Fin 16
  | 0 => 0 | 1 => 4 | 2 => 8 | 3 => 13 | 4 => 14 | 5 => 15
def minusLab : Fin 10 → Fin 16
  | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 5 | 4 => 6 | 5 => 7
  | 6 => 9 | 7 => 10 | 8 => 11 | 9 => 12
def pairCross (a b : Fin 16) : CMat 16 :=
  cmatAdd (cmatMul (Q a) (Q b)) (cmatMul (Q b) (Q a))
set_option maxHeartbeats 40000000 in
example : ∀ (b : Fin 6) (i j : Fin 6), i < j →
    innerQ (tgtQ b) (pairCross (plusLab i) (plusLab j)) = 0 := by decide
