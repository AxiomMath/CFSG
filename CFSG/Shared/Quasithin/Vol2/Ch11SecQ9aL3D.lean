module

public import CFSG.LocalAnalysis.AGLEmbedding.OneSmallDefs
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.L34Local
import CFSG.Quasithin.Vol2.Ch11SecQ9aL3D

namespace CFSG.HardMathSupport.Meierfrankenfeld.L34Offender
open CFSG.AGLEmbedding
open CFSG.Quasithin
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open scoped MatrixGroups Matrix
variable {K : Type} [Group K]

public theorem isSimpleGroup_of_isLinThreeFour (h : IsLinThreeFour K) : IsSimpleGroup K := by
  obtain ⟨e⟩ := KFactProofs.L34Local.nonempty_equiv_of_isLinThreeFour h
  have hk : Nat.card (GaloisField 2 2) = 4 := by
    rw [GaloisField.card 2 2 (by norm_num)]; norm_num
  have : IsSimpleGroup (projectiveSL 3 (GaloisField 2 2)) :=
    CFSG.Quasithin.Vol2.Ch11.SecS.C11P9A.isSimpleGroup_projectiveSL_four hk
  exact e.isSimpleGroup

end CFSG.HardMathSupport.Meierfrankenfeld.L34Offender
