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

def pairCross (i j : Fin 16) : CMat 16 :=
  cmatAdd (cmatMul (Q i) (Q j)) (cmatMul (Q j) (Q i))

def tgtQ : Fin 6 → CMat 16
  | 0 => Nq
  | 1 => Dq
  | 2 => Mq
  | 3 => SSq 0
  | 4 => SSq 1
  | 5 => SSq 2

/-! ## Sanity checks of the rational model -/


end DQMC.UVJGram
