module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Foundations.Basic
import Certificates.Kernel.SporCovPerm.M11Glue

namespace CFSG.KD.SporCovPerm.M11
open CFSG.StandardType.SporadicShape
open CFSG.Blueprint
open CFSG.Sporadic.Mathieu
open scoped Pointwise

public theorem m11_exists_sylow :
    ∃ S₀ : Sylow 3 ↥NativeSporadic.M11,
      (∀ Y : Subgroup ↥NativeSporadic.M11,
        Subgroup.normalizer ((S₀ : Subgroup ↥NativeSporadic.M11) : Set ↥NativeSporadic.M11) ≤ Y →
          Y = Subgroup.normalizer ((S₀ : Subgroup ↥NativeSporadic.M11) : Set ↥NativeSporadic.M11) ∨
            Y = ⊤) ∧
      IsPGroup 3 ↥(CFSG.generalizedFitting
        ↥(Subgroup.normalizer ((S₀ : Subgroup ↥NativeSporadic.M11) : Set ↥NativeSporadic.M11))) :=
  sporKRest_exists_sylow_of_normalizer S N card_M11 card_S card_N norm_eq cent N_max

end CFSG.KD.SporCovPerm.M11
