module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoAction
import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoPglFaithful

namespace CFSG.RankThree.PartTwo.Sec4.Item434CharThree
open CFSG
open Matrix
open CFSG.GorensteinWalter (PSL2 PGL2 PGammaL2)
open CFSG.ComponentClassification.CatalogueSchreierLinearTwo (pglAction semilinearAction semilinearEquivAut)
open scoped MatrixGroups

public theorem pglAction_injective (K : Type) [Field K] [Finite K] :
    Function.Injective (pglAction K) :=
  CFSG.ComponentClassification.CatalogueSchreierLinearTwo.pglAction_injective K

end CFSG.RankThree.PartTwo.Sec4.Item434CharThree
