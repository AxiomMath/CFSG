module

public import CFSG.LocalAnalysis.StandardType.GGSixOrderPAutTrialityBridge

public section

namespace CFSG.StandardType.TriBridge

open CFSG.Blueprint.Chevalley CFSG.StandardType.Triality

theorem d4_adjoint_equiv_om8
    {K : Type} [Field K] [Finite K] [CharP K 2] :
    ∃ Φ : adjointGroup .D4 K ≃* Om8 K, ∀ β ∈ rootFinset .D4, ∀ c : K,
      Φ ⟨pinnedX .D4 K β c, pinnedX_mem_adjointGroup β c⟩ = X8 (bLinv β) c := by
  refine ⟨bridge.symm, fun β hβ c => (MulEquiv.symm_apply_eq bridge).2 (Subtype.ext ?_)⟩
  have h := coe_bridge_X8 (K := K) (bLinv_mem (mem_rootFinset.1 hβ)) c
  exact (h.trans (congrArg (fun w => pinnedX TwistTag.D4.tag K w c) (bL_bLinv β))).symm

end CFSG.StandardType.TriBridge

end

namespace CFSG.LocalAnalysis.RankThreeUC.S15.GN15.FFO.D4
open CFSG.Blueprint.Chevalley
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LieType.Universal.Spin

public theorem nonempty_adjointGroup_equiv {K : Type} [Field K]
    [Finite K] [CharP K 2] :
    Nonempty (adjointGroup .D4 K ≃* orthElementaryGroup (quadPlus 4 K)) := by
  obtain ⟨Φ, -⟩ := CFSG.StandardType.TriBridge.d4_adjoint_equiv_om8 (K := K)
  exact ⟨Φ.trans ((CFSG.ComponentClassification.CatalogueBOrthogonalPointReindexCovariance.statedDerivedReindexEquiv
    (CFSG.ComponentClassification.CatalogueBOrthogonalPointData.plusIndexEquiv 4) (quadPlus 4 K)
    (coe_quadPlus 4 K)).symm.trans
    (CFSG.ComponentClassification.CatalogueBOrthogonalPointPlusBorel.plusDerivedEquiv 4 K
      (by norm_num)))⟩

end CFSG.LocalAnalysis.RankThreeUC.S15.GN15.FFO.D4
