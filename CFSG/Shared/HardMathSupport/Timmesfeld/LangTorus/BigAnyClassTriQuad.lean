module

public import CFSG.HardMathSupport.Timmesfeld.CrossChar.ExcInnerE8Five
import CFSG.HardMathSupport.Timmesfeld.LangTorus.BigAnyClassTriQuad

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.RankThree.PartOne.KE
open CFSG.LieType.SeitzGeneration
open CFSG.RankThree.Lattice
open scoped Matrix
set_option linter.unusedSectionVars false

public theorem e8PhiFourWeyl_sq_smul (δ : Fin Tag.E8.rank → ℤ) :
    e8PhiFourWeyl • e8PhiFourWeyl • δ = -δ := by
  rw [wordProd_smul_eq_wordMat_mulVec, wordProd_smul_eq_wordMat_mulVec, Matrix.mulVec_mulVec,
    e8FourMat_rel, Matrix.neg_mulVec, Matrix.one_mulVec]

end CFSG.HardMathSupport.Timmesfeld.CrossChar
