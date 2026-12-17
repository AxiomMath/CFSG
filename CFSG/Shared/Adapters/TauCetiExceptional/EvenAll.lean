module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Assembly.LieType
import CFSG.Adapters.TauCetiExceptional.EvenAll
import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofLieOrder

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem td4_order {S : Type} [Group S] {q : TauCeti.PrimePower}
    (hv : (TauCeti.LieTypeIndex.trialityD4 q).Valid)
    (e : S ≃* TauCeti.ValidLieTypeIndex.Group ⟨.trialityD4 q, hv⟩) :
    Finite S ∧ (Nat.card S).factorization q.p = 12 * q.exponent := by
  have hL := td4_blueprint_model hv e
  obtain ⟨hfin, -, hfac⟩ := CFSG.ComponentClassification.CatLeafProof.lieOrderFormulasInput S
    .trialityD4 0 q.p q.exponent (CFSG.Blueprint.LieModel.admissible hL) hL
  exact ⟨hfin, hfac⟩

end CFSG.LocalAnalysis.GLTheoremA
