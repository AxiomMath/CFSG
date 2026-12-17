module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Defs
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC326
open CFSG.ABGLocalTools (IsSylowOf)
variable {G : Type} [Group G] [Finite G] {P : Subgroup G}

public theorem pCore_le_sylow (h : IsSylowOf 3 P ⊤) : CFSG.pCore 3 G ≤ P := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdvd : ¬ 3 ∣ P.index := by
    have h' := (CFSG.ABGLocalTools.isSylowOf_iff.mp h).2.2
    rwa [Subgroup.relIndex_top_right] at h'
  have : (CFSG.pCore 3 G).Normal := CFSG.pCore_normal
  have hle := (CFSG.pCore_isPGroup (p := 3) (G := G)).le_sylow_of_normal
    (h.isPGroup.toSylow hdvd)
  simpa using hle

end CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC326
