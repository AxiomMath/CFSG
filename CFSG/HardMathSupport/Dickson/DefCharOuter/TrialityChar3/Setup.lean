module

public import CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3.CoreStatement
public import CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityThree
import CFSG.Adapters.TauCetiExceptional.TwistedD4Push
import CFSG.LieType.Chevalley.OddExceptionalOuterTwoRank
import CFSG.Shared.Adapters.TauCetiExceptional.TwistedD4Push

public section

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3

open CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley


theorem trialityThreeOuter_of_core (hcore : TrialityThreeCore) :
    CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityThreeOuter := by
  intro q hv S _ _ _ _ e hq3 β hβ hout
  obtain ⟨f, hf, K, _, _, σ, hK, hσ, ⟨e₁⟩⟩ := exists_graphFixed_of_tauCeti q hv e hq3
  have : CharP K 3 := Export.exc_charP_three_of_card K hK
  have : Finite (graphFixedRootGroup TwistTag.D4 K σ.toRingHom) :=
    Finite.of_equiv S e₁.toEquiv
  have hαp : MulAut.congr e₁ β ^ 3 = 1 := by
    rw [← map_pow, hβ, map_one]
  have hαin : MulAut.congr e₁ β ∉ CFSG.ComponentClassification.OuterAutomorphisms.inner
      (graphFixedRootGroup TwistTag.D4 K σ.toRingHom) := by
    rintro ⟨g, hg⟩
    apply hout (e₁.symm g)
    apply (MulAut.congr e₁).injective
    rw [CFSG.ComponentClassification.OuterAutomorphisms.congr_conj, e₁.apply_symm_apply]
    exact hg
  rcases DefCharGoodPlus.good (hcore f hf K hK σ hσ (MulAut.congr e₁ β) hαp hαin) with h | h
  · exact .inl (LieSemisimple.perfectInLayer_of_congr e₁ β h)
  · refine .inr ?_
    have hle := map_glaPPrimeCoreOf_fixSubgroup_le (e₁ : S →* _)
      (by rw [(MonoidHom.ker_eq_bot_iff _).2 e₁.injective]; exact bot_le) β (MulAut.congr e₁ β)
      (fun k => by
        change e₁ (β k) = e₁ (β (e₁.symm (e₁ k)))
        rw [MulEquiv.symm_apply_apply]) e₁.surjective Nat.prime_three
    rw [h, le_bot_iff] at hle
    exact (Subgroup.map_eq_bot_iff_of_injective _ e₁.injective).1 hle

end CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3
