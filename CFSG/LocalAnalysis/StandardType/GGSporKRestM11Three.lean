module

public import CFSG.LocalAnalysis.StandardType.GGSporKRestFStarNormalizer
public import CFSG.LocalAnalysis.StandardType.GGSporKRestOverP
public import CFSG.LocalAnalysis.StandardType.GGSporKRestTransport
public import Certificates.Certificate1023006
public import CFSG.Sporadic.Mathieu.M11
public import CFSG.Sporadic.Bridge.M11
import CFSG.Shared.Certificates.Kernel.SporCovPerm.M11Glue

public section

namespace CFSG.StandardType.SporadicShape

open CFSG.Blueprint CFSG.Sporadic.Mathieu

noncomputable def m11S0 :
    Sylow 3 ↥NativeSporadic.M11 :=
  Classical.choose KD.SporCovPerm.M11.m11_exists_sylow

theorem sporKRest_M11_normalizer_maximal :
    ∀ Y : Subgroup ↥NativeSporadic.M11,
      Subgroup.normalizer ((m11S0 : Subgroup ↥NativeSporadic.M11) : Set ↥NativeSporadic.M11) ≤ Y →
        Y = Subgroup.normalizer ((m11S0 : Subgroup ↥NativeSporadic.M11) : Set ↥NativeSporadic.M11) ∨
          Y = ⊤ :=
  (Classical.choose_spec KD.SporCovPerm.M11.m11_exists_sylow).1

theorem sporKRest_M11_fstar_normalizer :
    IsPGroup 3 ↥(CFSG.generalizedFitting
      ↥(Subgroup.normalizer ((m11S0 : Subgroup ↥NativeSporadic.M11) : Set ↥NativeSporadic.M11))) :=
  (Classical.choose_spec KD.SporCovPerm.M11.m11_exists_sylow).2

theorem sporKRest_coverOrUnmarked_M11_3_carrier :
    SporKRestCoverOrUnmarked 3 ↥NativeSporadic.M11 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact ggSporKRest_coverOrUnmarked_of_fstar_isPGroup (by norm_num)
    (sporKRest_fstar_of_normalizer_maximal m11S0 sporKRest_M11_normalizer_maximal
      sporKRest_M11_fstar_normalizer)

theorem sporKRest_coverOrUnmarked_M11_3 :
    SporKRestCoverOrUnmarked 3 (TauCeti.CFSGIndex.sporadic .M11).Group := by
  let : Mul TauCeti.SporadicName.M11.Group := Monoid.toMul
  obtain ⟨e⟩ := CFSG.Sporadic.Bridge.M11.nonempty_mulEquiv
  show SporKRestCoverOrUnmarked 3 TauCeti.SporadicName.M11.Group
  exact SporKRestCoverOrUnmarked.of_mulEquiv e sporKRest_coverOrUnmarked_M11_3_carrier

end CFSG.StandardType.SporadicShape
