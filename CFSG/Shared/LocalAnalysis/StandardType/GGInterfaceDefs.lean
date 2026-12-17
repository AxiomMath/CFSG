module

public import CFSG.ClassicalInvolution.ModelFacts.RootLength
public import CFSG.LocalAnalysis.StandardType.GGInterfaceDefs
import CFSG.LieType.HighestRoot.RootsBasic

namespace CFSG.StandardType.RCKRP
open CFSG.LieType.Universal
open CFSG.StandardType
open CFSG.ClassicalInvolution.ModelFacts
open CFSG.LieType.RootSystem
open scoped MatrixGroups commutatorElement

public theorem rckTw_isLongestRoot_of_longRoot
    {K : Type*} [Group K] {D : UniversalRootDatum K}
    (hirr : IsIrreducible D.cartan) (hdiv : D.divisible = ∅)
    {β : Fin D.rank → ℤ} (hβ : GGLongRoot D β) : IsLongestRoot D β := by
  obtain ⟨w, γ₀, hγ₀, hmax, hβeq⟩ := hβ
  have hL : IsLongestRoot D γ₀ :=
    RCKK1I.rckK1Ilrc_isLongestRoot_of_maxHeight hirr hdiv hγ₀ hmax
  have hmap : IsLongestRoot D (weylAction D.isFiniteType w γ₀) := hL.map_weylAction w
  simpa [hβeq] using hmap

end CFSG.StandardType.RCKRP
