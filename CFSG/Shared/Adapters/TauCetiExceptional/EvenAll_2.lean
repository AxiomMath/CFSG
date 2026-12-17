module

public import CFSG.Adapters.TauCetiExceptional.EvenAll
import CFSG.LieType.Chevalley.ExceptionalG2F4ModelSchreier

namespace CFSG.RankThree.PartOne.SLB4A
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open TauCeti
open CFSG.TauCetiBridge.Even

public theorem exists_equiv_adjointGroup {τ : Tag} {c : PrimePower → LieTypeIndex}
    (hB : UntwistedBridgeAll τ c) (q : PrimePower) (hv : (c q).Valid) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q.card ∧
      Nonempty (ValidLieTypeIndex.Group ⟨c q, hv⟩ ≃* adjointGroup τ K) := by
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  have hK : Nat.card (GaloisField q.p q.exponent) = q.card := by
    rw [GaloisField.card _ _ q.exponent_pos.ne', PrimePower.card_def]
  obtain ⟨e⟩ := hB q hv (GaloisField q.p q.exponent) hK
  exact nonempty_mulEquiv_adjointGroup τ (G := ValidLieTypeIndex.Group ⟨c q, hv⟩)
    ⟨GaloisField q.p q.exponent, inferInstance, inferInstance, hK, ⟨e.symm⟩⟩

end CFSG.RankThree.PartOne.SLB4A
