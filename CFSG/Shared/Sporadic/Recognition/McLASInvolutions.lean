module

public import CFSG.Blueprint.NativeSporadic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Sporadic.Recognition.McLASInvolutions

namespace CFSG.OddStandard.Solomon75.Sec6Gen45

public theorem isConj_of_equiv_McL
    {G : Type} [Group G] (e : G ≃* Blueprint.NativeSporadic.McL) (u v : G) (hu : orderOf u = 2)
    (hv : orderOf v = 2) : IsConj u v :=
  @isConj_of_mulEquiv G Blueprint.NativeSporadic.McL _
    Units.instGroup e (fun s t hs ht => Sporadic.Recognition.McLAS.mcl_involutions_conj s t hs ht)
    u v hu hv

end CFSG.OddStandard.Solomon75.Sec6Gen45
