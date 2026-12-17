module

public import CFSG.LocalAnalysis.AGLEmbedding.CaseThreeSporAlt
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanChevInnerCover

namespace CFSG.AGLEmbedding

public theorem coverWeakGen_of_normalizerGen {L : Type} [Group L] (hL : LiftableNormalizerGen L) :
    @CoverWeakGen L _ 3 ⟨Nat.prime_three⟩ := by
  intro K _ _ π hπ hker _ _ hZp _ T
  have e : K ⧸ Subgroup.center K ≃* L :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective π hπ)
  exact weakCore_eq_top_of_normalizerGen hL e hZp T

end CFSG.AGLEmbedding
