module

public import CFSG.RankThree.E6.RootLatticeTools
public import CFSG.RankThree.Lattice.SteinbergBIListMatrix
import CFSG.RankThree.PartOne.KE.CTStatement

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.I102UniqAux
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.RankThree.E6
open CFSG.RankThree.Lattice
set_option linter.unusedSectionVars false

public theorem weylMatrix_wordProd (τ : Tag) (l : List (Fin τ.rank)) :
    weylMatrix ((coxeterSystem τ).wordProd l) = wordMat τ l := by
  ext i j
  rw [weylMatrix_apply, CFSG.RankThree.PartOne.KE.wordProd_smul_eq_wordMat_mulVec, Matrix.mulVec_single_one]
  rfl

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.I102UniqAux
