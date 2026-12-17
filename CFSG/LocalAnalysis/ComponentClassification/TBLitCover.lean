module

public import CFSG.LocalAnalysis.ComponentClassification.TBLitStepOne

public noncomputable section

namespace CFSG.ComponentClassification.TBLit

open CFSG Subgroup CFSG.ComponentClassification.UnbalancingLocal

theorem twoComponent_coreQuotient_quasisimple {X : Type*} [Group X] [Finite X] {x : X}
    {L : Subgroup X} (hLx : L ≤ centralizer ({x} : Set X))
    (hL : IsPComponent 2 (L.subgroupOf (centralizer ({x} : Set X)))) :
    IsQuasisimple (L ⧸ pPrimeCore 2 L) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  CatalogueBPrimeJoin.quasisimple_primeCore_quotient_of_equiv 2 (subgroupOfEquivOfLe hLx)
    (CatalogueBHeldSmallCore.pComponent_coreQuotient_quasisimple 2 _ hL)

noncomputable def coreQuotientCenterEquiv (L : Type*) [Group L] :
    (L ⧸ pPrimeCore 2 L) ⧸ center (L ⧸ pPrimeCore 2 L) ≃* L ⧸ Open.fusionZStar L :=
  (QuotientGroup.quotientMulEquivOfEq
      (map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (pPrimeCore 2 L))
        (center (L ⧸ pPrimeCore 2 L))).symm).trans
    ((QuotientGroup.quotientQuotientEquivQuotient _ _ (le_centralPreimage _)).trans
      (QuotientGroup.quotientMulEquivOfEq (fusionZStar_eq_centralPreimage L).symm))

noncomputable def coreQuotientEquiv_of_center_eq_bot (L : Type*) [Group L]
    (h : center (L ⧸ pPrimeCore 2 L) = ⊥) : L ⧸ pPrimeCore 2 L ≃* L ⧸ Open.fusionZStar L :=
  (QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq h.symm)).trans
    (coreQuotientCenterEquiv L)

end CFSG.ComponentClassification.TBLit

end

namespace CFSG.ComponentClassification.GS82PumpInputs.P10
open CFSG
open Subgroup

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.PumpRigid.isPGroup_two_center_hat (Y : Type) [Group Y] [Finite Y] :
    IsPGroup 2 ↥(center (Y ⧸ pPrimeCore 2 Y)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Sol78.center_isPGroup_two (pPrimeCore_quotient_pPrimeCore_eq_bot 2)

end CFSG.ComponentClassification.GS82PumpInputs.P10
