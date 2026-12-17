module

public import CFSG.Quasithin.Background.Module
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.Quasithin
open scoped commutatorElement
variable {V : Type*} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem isElementaryAbelian_two_of {E : Subgroup (MulAut V)} (hE : IsElemAbelian2 E) :
    IsElementaryAbelian 2 E :=
  { toIsMulCommutative := ⟨⟨fun a b => Subtype.ext (hE.1 a a.2 b b.2)⟩⟩
    exponent_dvd_p := Monoid.exponent_dvd_iff_forall_pow_eq_one.2
      (fun a => Subtype.ext (by simpa using hE.2 a a.2)) }

end CFSG.CGT.PushingUpLit.CGT6
