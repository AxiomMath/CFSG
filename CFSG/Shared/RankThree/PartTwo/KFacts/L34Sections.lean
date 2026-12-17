module

public import CFSG.Open.PGLModelDefs
import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
import CFSG.RankThree.PartTwo.KFacts.L34Sections

namespace CFSG.RankThree.PartTwo.Sec20

public theorem isSimpleGroup_projSL_three_galois_four :
    IsSimpleGroup (CFSG.Assembly.RankThreeEven.projSL 3 (GaloisField 2 2)) := by
  have := (CFSG.LinearGroups.linear_projective_simple (K := GaloisField 2 2) (n := 3)
    (by norm_num) (Or.inl le_rfl)).2.1
  set e : Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2) ≃*
      CFSG.Assembly.RankThreeEven.projSL 3 (GaloisField 2 2) :=
    (QuotientGroup.quotientMulEquivOfEq
      (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.scalars_eq_center 3
        (GaloisField 2 2)).symm).trans
      (KFacts.L34.projSLEquivProjectiveSL 3 (GaloisField 2 2)).symm
  exact e.symm.isSimpleGroup

end CFSG.RankThree.PartTwo.Sec20
