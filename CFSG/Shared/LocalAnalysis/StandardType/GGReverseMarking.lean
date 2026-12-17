module

public import CFSG.LocalAnalysis.StandardType.GGSixStepTwoKGroup
import CFSG.LocalAnalysis.StandardType.GGReverseMarking

namespace CFSG.StandardType
open CFSG.Assembly

public theorem largeEvenMarking_of_rawDatum_inn {X : Type} [Group X]
    (hX : CFSG.Assembly.IsQuasisimple X) {lab : LargeEvenLabel}
    (hlab : LargeEvenInLambda2 lab) (hChev : GGChevStTag lab) {Q : LargeEvenRawCont}
    (hraw : LargeEvenRawDatum lab Q)
    (hQ : ∀ (R : Type) [Group R] (I F : Set (MulAut R)), Q R I F →
      Nonempty (X ⧸ Subgroup.center X ≃* R) ∧ LargeEvenInnSet R ⊆ I) :
    LargeEvenMarking X (fun lab R _ I _ _ => GGChevStTag lab ∧ LargeEvenInnSet R ⊆ I) := by
  have : IsSimpleGroup (X ⧸ Subgroup.center X) := hX.2
  refine ⟨hX.1, lab, hlab, ?_⟩
  refine largeEvenRawDatum_mono (fun R _ I F hRI => ?_) hraw
  obtain ⟨⟨e⟩, hInn⟩ := hQ R I F hRI
  exact ⟨e.symm.isSimpleGroup, exists_noncomm_of_mulEquiv' e
    (exists_mul_ne_mul_centerQuot_of_perfect hX.1 inferInstance), e, hChev, hInn⟩

end CFSG.StandardType
