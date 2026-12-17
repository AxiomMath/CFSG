module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient

public section

namespace CFSG.HardMathSupport.Foote.Bridges

open SemidirectProduct

abbrev zpowersAction (K : Type) [Group K] (φ : MulAut K) : Subgroup.zpowers φ →* MulAut K :=
  (Subgroup.zpowers φ).subtype

lemma fixed_of_comm {N G : Type} [Group N] [Group G] (ψ : G →* MulAut N) (g : G) (t : N)
    (h : (SemidirectProduct.inl t : N ⋊[ψ] G) * SemidirectProduct.inr g =
      SemidirectProduct.inr g * SemidirectProduct.inl t) :
    ψ g t = t := by
  have h2 : (SemidirectProduct.inl (ψ g t) : N ⋊[ψ] G) = SemidirectProduct.inl t := by
    rw [SemidirectProduct.inl_aut, map_inv SemidirectProduct.inr g, ← h, mul_inv_cancel_right]
  exact SemidirectProduct.inl_injective h2

end CFSG.HardMathSupport.Foote.Bridges

end
