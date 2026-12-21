import Detmc

open DQMC DQMC.Rung
namespace Generated

theorem class0 : Certified 0 (3) (1/2) ![(4), (4), (4)] ![(0), (0), (0)] ![(2), (2), (2)] := by
  apply Witness.sound
  constructor
  · norm_num [Compatible]
  · constructor <;> norm_num [d, Fin.sum_univ_succ, Fin.forall_fin_succ]
#print axioms class0

theorem class1 : ¬ ∃ A B, Witness 1 (3) (1/2) ![(4), (4), (4)] A B := by
  rw [witness_iff]
  norm_num [Compatible, Cone.Region, d, Fin.sum_univ_succ, Fin.forall_fin_succ]
#print axioms class1

theorem class2 : ¬ ∃ A B, Witness 2 (3) (1/2) ![(4), (4), (4)] A B := by
  rw [witness_iff]
  norm_num [Compatible, Cone.Region, d, Fin.sum_univ_succ, Fin.forall_fin_succ]
#print axioms class2

theorem class3 : ¬ ∃ A B, Witness 3 (3) (1/2) ![(4), (4), (4)] A B := by
  rw [witness_iff]
  norm_num [Compatible, Cone.Region, d, Fin.sum_univ_succ, Fin.forall_fin_succ]
#print axioms class3

end Generated
