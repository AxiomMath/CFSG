module

public import CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport.FamilyReduction
public import CFSG.Blueprint.Catalog
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

open CFSG.LieType.SeitzGeneration CFSG.Blueprint CFSG.Blueprint.Chevalley

namespace CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport

theorem g2ThreeCatBasic_of_native
    (hB : ∀ (q : TauCeti.PrimePower) (hv : (TauCeti.LieTypeIndex.G2 q).Valid)
      (K : Type) [Field K] [Finite K], Nat.card K = q.card →
        Nonempty (AdjointQuotient .G2 K ≃*
          TauCeti.ValidLieTypeIndex.Group ⟨TauCeti.LieTypeIndex.G2 q, hv⟩))
    (hfin : ∀ (K : Type) [Field K] [Finite K], Finite (adjointGroup .G2 K))
    (hcen : ∀ (K : Type) [Field K] [Finite K], Subgroup.center (adjointGroup .G2 K) = ⊥) :
    G2ThreeCatBasic := by
  intro q hv _
  have : Fact q.p.Prime := ⟨q.prime_p⟩
  let K := GaloisField q.p q.exponent
  have hK : Nat.card K = q.card := by
    rw [TauCeti.PrimePower.card_def]
    exact GaloisField.card q.p q.exponent q.exponent_pos.ne'
  obtain ⟨e⟩ := hB q hv K hK
  have hfinK := hfin K
  refine ⟨?_, ?_⟩
  · have : Finite (AdjointQuotient .G2 K) := inferInstanceAs (Finite (_ ⧸ _))
    exact Finite.of_equiv _ e.toEquiv
  · have e' : AdjointQuotient .G2 K ≃* ↥(adjointGroup .G2 K) :=
      (QuotientGroup.quotientMulEquivOfEq (hcen K)).trans QuotientGroup.quotientBot
    exact center_eq_bot_congr (e'.symm.trans e) (hcen K)

end CFSG.HardMathSupport.Seitz.G2Anisotropic.ExceptionsTransport
