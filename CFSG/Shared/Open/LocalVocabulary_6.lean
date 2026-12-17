module

public import CFSG.Open.LocalVocabulary
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian

namespace CFSG.LieType.SeitzGeneration.QuasiHigh

public theorem isElementaryAbelian_of_isElemAbelian {G : Type*} [Group G] {p : ℕ} {E : Subgroup G}
    (hE : CFSG.Open.IsElemAbelian p E) : CFSG.IsElementaryAbelian p E :=
  { toIsMulCommutative := hE.1
    exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun x =>
      Subtype.ext (by rw [Subgroup.coe_pow, hE.2 x x.2, Subgroup.coe_one]) }

end CFSG.LieType.SeitzGeneration.QuasiHigh

namespace CFSG.LargeExtraspecial.S12Insp5

public theorem isElementaryAbelian_of_isElemAbelian {X : Type*} [Group X] {E : Subgroup X}
    (hE : CFSG.Open.IsElemAbelian 2 E) : IsElementaryAbelian 2 E where
  is_comm := hE.1.is_comm
  exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun x =>
    Subtype.ext (by simpa using hE.2 x x.2)

end CFSG.LargeExtraspecial.S12Insp5
