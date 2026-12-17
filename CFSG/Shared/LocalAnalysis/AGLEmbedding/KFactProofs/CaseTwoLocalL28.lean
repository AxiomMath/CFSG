module

public import CFSG.LocalAnalysis.AGLEmbedding.CaseTwoDefs
import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.CaseTwoLocalL28

namespace CFSG.AGLEmbedding

public theorem card_sylow_three_of_isCaseTwoGroup {K : Type} [Group K] [Finite K]
    (hK : IsCaseTwoGroup 3 K) (T : Sylow 3 K) : Nat.card T = 9 := by
  obtain ⟨ε₀⟩ := KFactProofs.L28Local.nonempty_equiv_G8 hK
  exact KFactProofs.L28Local.card_sylow_three ε₀ T

end CFSG.AGLEmbedding

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.AGLEmbedding
open Subgroup

public theorem isCyclic_sylow_three_of_l28 {K : Type} [Group K] [Finite K] (hK : IsCaseTwoGroup 3 K)
    (T : Sylow 3 K) : IsCyclic (T : Subgroup K) := by
  obtain ⟨ε⟩ := CFSG.AGLEmbedding.KFactProofs.L28Local.nonempty_equiv_G8 hK
  have hT9 : Nat.card (T : Subgroup K) = 9 :=
    CFSG.AGLEmbedding.KFactProofs.L28Local.card_sylow_three ε T
  have hE9 : Nat.card ((T : Subgroup K).map ε.toMonoidHom) = 9 := by
    rw [← hT9]
    exact (Nat.card_congr (ε.subgroupMap (T : Subgroup K)).toEquiv).symm
  obtain ⟨g, hg⟩ := CFSG.AGLEmbedding.KFactProofs.L28Local.exists_conj_of_card_nine
    CFSG.Quasithin.F6.L28Res.card_G8 hE9 CFSG.AGLEmbedding.KFactProofs.L28Local.card_T0
  let κ : ((T : Subgroup K).map ε.toMonoidHom) →* CFSG.AGLEmbedding.KFactProofs.L28Local.T0 :=
    ((MulAut.conj g).toMonoidHom.comp ((T : Subgroup K).map ε.toMonoidHom).subtype).codRestrict
      _ fun y => (hg y).1 y.2
  have hκ : Function.Injective κ := by
    intro a b hab
    have := congrArg (Subtype.val : _ → CFSG.Quasithin.F6.L28Res.G8) hab
    exact Subtype.ext ((MulAut.conj g).injective this)
  have hcyc : IsCyclic ((T : Subgroup K).map ε.toMonoidHom) := by
    have : IsCyclic CFSG.AGLEmbedding.KFactProofs.L28Local.T0 := by
      unfold CFSG.AGLEmbedding.KFactProofs.L28Local.T0
      infer_instance
    exact isCyclic_of_injective κ hκ
  exact (MulEquiv.isCyclic (ε.subgroupMap (T : Subgroup K))).mpr hcyc

end CFSG.LocalAnalysis.RankFourTheoremC
