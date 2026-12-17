module

public import CFSG.RankThree.Chevalley.SteinbergBID4Restrict
public import CFSG.RankThree.PartOne.KE.D4TranspositionInterface

namespace CFSG.StandardType.NTPlane
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.RankThree.PartOne.KE
open CFSG.RankThree.Chevalley

public theorem frobShapeAux_exists_d4Idx {j : Fin Tag.E6.rank} (hj : j ∈ d4Nodes .E6) :
    ∃ k : Fin Tag.D4.rank, d4Idx k = j := by
  have hj1 : 1 ≤ j.val := hj.1
  have hj4 : j.val ≤ 4 := hj.2
  refine ⟨⟨j.val - 1, by change j.val - 1 < 4; omega⟩, ?_⟩
  ext
  simp [d4Idx]
  omega

end CFSG.StandardType.NTPlane
