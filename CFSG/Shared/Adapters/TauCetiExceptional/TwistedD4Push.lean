module

public import CFSG.LieType.Chevalley.GraphFixedData
import CFSG.Adapters.TauCetiExceptional.TwistedD4Push
import CFSG.LieType.Chevalley.OddExceptionalOuterTwoRank

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley

public theorem exists_graphFixed_of_tauCeti (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.trialityD4 q).Valid) {S : Type} [Group S]
    (e : S ≃* TauCeti.ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) (hq3 : q.p = 3) :
    ∃ (f : ℕ) (_ : 1 ≤ f) (K : Type) (_ : Field K) (_ : Finite K) (σ : K ≃+* K),
      Nat.card K = (3 ^ f) ^ 3 ∧ (∀ c, σ c = c ^ (3 ^ f)) ∧
        Nonempty (S ≃* graphFixedRootGroup TwistTag.D4 K σ.toRingHom) := by
  obtain ⟨f, hfq⟩ : ∃ f, q.exponent = f := ⟨_, rfl⟩
  have hf : 1 ≤ f := by
    rw [← hfq]
    exact q.exponent_pos
  have hqcard : q.card = 3 ^ f := by
    rw [TauCeti.PrimePower.card_def, hq3, hfq]
  have hp2 : q.p ≠ 2 := by
    rw [hq3]
    norm_num
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hK₀ : Nat.card (GaloisField 3 (3 * f)) = (3 ^ f) ^ 3 := by
    rw [GaloisField.card 3 (3 * f) (by omega), ← pow_mul, mul_comm]
  have hσ₀ : ∀ c : GaloisField 3 (3 * f),
      iterateFrobenius (GaloisField 3 (3 * f)) 3 f c = c ^ 3 ^ f := fun c => by
    rw [iterateFrobenius_def]
  obtain ⟨b⟩ := CFSG.TauCetiBridge.Twisted.twistedBridge_trialityD4 q hv hp2
    (GaloisField 3 (3 * f)) (by rw [hK₀, hqcard]; rfl)
    (iterateFrobenius (GaloisField 3 (3 * f)) 3 f)
    (fun c => by rw [hqcard]; exact hσ₀ c)
  have hmodel : TwistedChevalleyModel S TwistTag.D4 (3 ^ f) := by
    unfold TwistedChevalleyModel
    exact ⟨GaloisField 3 (3 * f), inferInstance, inferInstance, hK₀,
      iterateFrobenius (GaloisField 3 (3 * f)) 3 f, hσ₀, ⟨e.trans b.symm⟩⟩
  obtain ⟨K, _, _, σ, hK, hσ, ⟨e₁⟩⟩ :=
    exists_mulEquiv_graphFixedRootGroup_card TwistTag.D4 Nat.prime_three hf hmodel
  exact ⟨f, hf, K, inferInstance, inferInstance, σ, hK, hσ, ⟨e₁⟩⟩

end CFSG.HardMathSupport.Dickson.DefCharOuter.TrialityChar3
