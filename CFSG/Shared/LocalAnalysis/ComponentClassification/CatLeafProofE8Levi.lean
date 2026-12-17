module

public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofE8Levi
public import CFSG.RankThree.Chevalley.SteinbergBNF4Block

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.ComponentClassification.CatLeafProof
open scoped MatrixGroups

public theorem mem_range_e8E7Node (j : Fin Tag.E8.rank) :
    j ∈ Set.range e8E7Node ↔ j ≠ 7 := by
  fin_cases j <;> decide

end CFSG.LocalAnalysis.GLTheoremA
