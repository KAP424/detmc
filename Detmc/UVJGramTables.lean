import Detmc.UVJGramTableDefs

set_option maxHeartbeats 4000000

namespace DQMC.UVJGram

theorem testQ_target (f : Fin 16) (b : Fin 6) :
    innerQ (testQ f) (tgtQ b) = facetM f b := by
  fin_cases f <;> fin_cases b <;>
    norm_num [facetM, testQ, innerQ, tgtQ, coeffM, cmatScale, cmatAdd, cmatMul, Nq, Dq, Mq,
      SSq, S1, S2, Q, Qab, p1_2, p2_2, liftM, bil, ann, P4, kron2, P2, d2, m2, I2, X2, Z2, Y2i,
      numMode, n1, n2, Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

theorem wP_eq (f : Fin 16) (i : Fin 6) :
    wPM f i = (-1 / 2 : Rat) * innerQ (testQ f) (pairCross (plusLab i) (plusLab i)) := by
  fin_cases f <;> fin_cases i <;>
    norm_num [wPM, testQ, innerQ, pairCross, plusLab, tgtQ, coeffM, cmatScale, cmatAdd, cmatMul, Nq, Dq, Mq,
      SSq, S1, S2, Q, Qab, p1_2, p2_2, liftM, bil, ann, P4, kron2, P2, d2, m2, I2, X2, Z2, Y2i,
      numMode, n1, n2, Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

theorem wM_eq (f : Fin 16) (j : Fin 10) :
    wMM f j = (1 / 2 : Rat) * innerQ (testQ f) (pairCross (minusLab j) (minusLab j)) := by
  fin_cases f <;> fin_cases j <;>
    norm_num [wMM, testQ, innerQ, pairCross, minusLab, tgtQ, coeffM, cmatScale, cmatAdd, cmatMul, Nq, Dq, Mq,
      SSq, S1, S2, Q, Qab, p1_2, p2_2, liftM, bil, ann, P4, kron2, P2, d2, m2, I2, X2, Z2, Y2i,
      numMode, n1, n2, Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

theorem wP_nonneg (f : Fin 16) (i : Fin 6) : 0 <= wPM f i := by
  fin_cases f <;> fin_cases i <;> norm_num [wPM]

theorem wM_nonneg (f : Fin 16) (j : Fin 10) : 0 <= wMM f j := by
  fin_cases f <;> fin_cases j <;> norm_num [wMM]

theorem offdiag_plus (f : Fin 16) (i j : Fin 6) (hij : i.val < j.val) :
    innerQ (testQ f) (pairCross (plusLab i) (plusLab j)) = 0 := by
  fin_cases f <;> fin_cases i <;> fin_cases j <;> simp_all <;>
    norm_num [testQ, innerQ, pairCross, plusLab, tgtQ, coeffM, cmatScale, cmatAdd, cmatMul, Nq, Dq, Mq,
      SSq, S1, S2, Q, Qab, p1_2, p2_2, liftM, bil, ann, P4, kron2, P2, d2, m2, I2, X2, Z2, Y2i,
      numMode, n1, n2, Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

theorem offdiag_minus (f : Fin 16) (i j : Fin 10) (hij : i.val < j.val) :
    innerQ (testQ f) (pairCross (minusLab i) (minusLab j)) = 0 := by
  fin_cases f <;> fin_cases i <;> fin_cases j <;> simp_all <;>
    norm_num [testQ, innerQ, pairCross, minusLab, tgtQ, coeffM, cmatScale, cmatAdd, cmatMul, Nq, Dq, Mq,
      SSq, S1, S2, Q, Qab, p1_2, p2_2, liftM, bil, ann, P4, kron2, P2, d2, m2, I2, X2, Z2, Y2i,
      numMode, n1, n2, Matrix.mul_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply, Fin.sum_univ_succ, Fin.sum_univ_zero]

end DQMC.UVJGram
