module

public import CFSG.Open.FusionDefs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PPrimeCore

namespace CFSG.ComponentClassification.GrSLit.GrS4
open CFSG
open Subgroup
open scoped Pointwise

public theorem fusionZStar_eq_comap_pPrimeCore (L : Type*) [Group L] :
    Open.fusionZStar L =
      (center (L ⧸ pPrimeCore 2 L)).comap (QuotientGroup.mk' (pPrimeCore 2 L)) := by
  have h : Open.fusionOddCore L = pPrimeCore 2 L := EvenSporadicStandard.M24Std.KForm.Mod.fusionOddCore_eq_pPrimeCore L
  have key : ∀ (N N' : Subgroup L) [N.Normal] [N'.Normal], N = N' →
      (center (L ⧸ N)).comap (QuotientGroup.mk' N) =
        (center (L ⧸ N')).comap (QuotientGroup.mk' N') := by
    intro N N' _ _ hNN'
    subst hNN'
    rfl
  exact key _ _ h

end CFSG.ComponentClassification.GrSLit.GrS4

namespace CFSG.LocalAnalysis.WeakClosure81.OddCoreLiftSC
open CFSG.Open
open Subgroup

public theorem odd_card_fusionOddCore (X : Type) [Group X] [Finite X] :
    Odd (Nat.card (fusionOddCore X)) := by
  have : Fact (Nat.Prime 2) := Nat.fact_prime_two
  have h : fusionOddCore X = CFSG.pPrimeCore 2 X := by
    unfold fusionOddCore CFSG.pPrimeCore
    congr 1
    ext K
    simp [Nat.coprime_two_left]
  rw [h]
  exact Nat.coprime_two_left.1 (CFSG.pPrimeCore_coprime_card (p := 2) (G := X))

end CFSG.LocalAnalysis.WeakClosure81.OddCoreLiftSC
