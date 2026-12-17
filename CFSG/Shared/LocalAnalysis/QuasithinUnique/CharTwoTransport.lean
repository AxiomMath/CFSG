module

public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
import CFSG.LocalAnalysis.QuasithinUnique.CharTwoTransport

namespace CFSG.Quasithin.Ch3E213M
open CFSG.QuasithinUnique
variable {G : Type*} [Group G] {H : Subgroup G}

public theorem isCharacteristicP_of_charTwo (h : CharTwo H) : CFSG.IsCharacteristicP 2 H :=
  CFSG.QuasithinUnique.charTwo_iff_isCharacteristicP.mp h

end CFSG.Quasithin.Ch3E213M

namespace CFSG.QuasithinUnique.A5.C25
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

public theorem charTwo_sup {K T : Subgroup G} (hK : CharTwo K) (hT : IsPGroup 2 T)
    (hTK : T ≤ Subgroup.normalizer (K : Set G)) : CharTwo (K ⊔ T) :=
  CFSG.QuasithinUnique.CharTwo.sup_of_le_normalizer hK hT hTK

end CFSG.QuasithinUnique.A5.C25

namespace CFSG.CGT.PushingUpLit.BHS
open CFSG.Open
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

public theorem two_two_core {G L : Subgroup Γ} (hG : CharTwo G) (hOL : pCoreOf 2 G ≤ L) (hLG : L ≤ G) :
    CharTwo L := CFSG.QuasithinUnique.CharTwo.of_pCoreOf_le hG hLG hOL

end CFSG.CGT.PushingUpLit.BHS
