module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
import CFSG.GroupTheory.ElemAbelianClosure

namespace CFSG

public theorem IsElementaryAbelian.two_of_forall_mul_self {G : Type*} [Group G] {E : Subgroup G}
    (hc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hsq : ∀ a ∈ E, a * a = 1) :
    IsElementaryAbelian 2 E :=
  IsElementaryAbelian.of_forall hc fun a ha => by rw [pow_two]; exact hsq a ha

end CFSG

namespace CFSG.Quasithin.Vol2.Ch11.SecC.O8S

public theorem isElementaryAbelian_of {G : Type*} [Group G] {B : Subgroup G}
    (hc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) (hs : ∀ a ∈ B, a ^ 2 = 1) :
    CFSG.IsElementaryAbelian 2 ↥B := CFSG.IsElementaryAbelian.of_forall hc hs

end CFSG.Quasithin.Vol2.Ch11.SecC.O8S
