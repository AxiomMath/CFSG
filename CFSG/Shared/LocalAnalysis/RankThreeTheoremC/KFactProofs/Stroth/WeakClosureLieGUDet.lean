module

public import CFSG.LocalAnalysis.ComponentInitial.LinearUnitaryField
public import CFSG.LocalAnalysis.StandardType.GGClassicalBlockDefs
public import CFSG.Open.StatedDefs
import CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosureLieGUDet

namespace CFSG.StandardType
open CFSG.Open (StatedSU StatedSL)
open CFSG.StandardType.ClassicalBlocks (GUFull)

public theorem mem_statedSU_of_mem_unitaryFull {m Q p f : ℕ} {E : Type} [Field E]
    (h : CFSG.LocalAnalysis.ComponentInitial.UnitaryFieldData p f E) (hQ : Q = p ^ f)
    {A : GL (Fin m) E} (hA : A ∈ GUFull m Q E)
    (hdet : (A : Matrix (Fin m) (Fin m) E).det = 1) : A ∈ StatedSU m Q E :=
  CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.mem_statedSU_of_mem_statedGU
    h hQ hA hdet

end CFSG.StandardType
