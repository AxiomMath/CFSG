module

public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedCatalogG2EvenCalculus
public import CFSG.LocalAnalysis.ComponentInitial.RootDiagonalConjugation

namespace CFSG.RankThree.PartOne.KFU
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.ComponentClassification.UnbalancedCatalog
open scoped Pointwise
variable {K : Type} [Field K]

public theorem rootChar_g2 (c : Fin Tag.G2.rank → Kˣ) (v : Fin Tag.G2.rank → ℤ) :
    rootChar c v = c g2ia ^ v g2ia * c g2ir ^ v g2ir :=
  Fin.prod_univ_two (fun i => c i ^ v i)

end CFSG.RankThree.PartOne.KFU
