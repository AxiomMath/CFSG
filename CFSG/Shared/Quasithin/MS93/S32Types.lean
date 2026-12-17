module

public import CFSG.Quasithin.MS93.S32Types
public import CFSG.Quasithin.MS93.S38EFFHyp

namespace CFSG.Quasithin.MS93.S38E
open CFSG.Quasithin
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {T : Subgroup G} {L : Subgroup G} {F : Type} [CommGroup F] {ρ : ↥M →* MulAut F}

public theorem IsIrrRep.card_quot_center (hρ : IsIrrRep L ρ) (h : PUHyp M T L) :
    Nat.card (↥(IsIrrRep.imL L ρ) ⧸ Subgroup.center ↥(IsIrrRep.imL L ρ)) =
      Nat.card (S32.Lstar L) :=
  (Nat.card_congr (CFSG.LieType.CurtisTits.centralQuotientEquivOfIsQuasisimple h.quasisimple
    (hρ.quotHom_surjective h) (CFSG.LieType.CurtisTits.ker_le_center_of_isQuasisimple
      h.quasisimple (hρ.quotHom_ne_one h))).toEquiv).symm

end CFSG.Quasithin.MS93.S38E
