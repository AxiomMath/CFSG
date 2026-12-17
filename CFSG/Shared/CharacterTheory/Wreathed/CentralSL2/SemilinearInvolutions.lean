module

public import CFSG.CharacterTheory.Wreathed.CentralSL2.ProjectiveMap
import CFSG.CharacterTheory.Wreathed.CentralSL2.SemilinearInvolutions
import CFSG.Mathlib.GroupTheory.SemidirectProduct

namespace CFSG.Wreathed.OriginalAllPrime.Sec11W
open Matrix
open CFSG.Wreathed.CyclicCentralSL2Extension
open CFSG.Wreathed.CentralSL2
variable {F : Type} [Field F] {b : Fˣ} {m : ℕ} {hm : 0 < m} {heven : Even m} {Sigma : Subgroup (F ≃+* F)} {hSigma : ∀ σ ∈ Sigma, σ (b : F) = b}

public theorem conj_inl_specialInclusion_eq {h : SemilinearExtension F b m hm heven Sigma hSigma}
    {G : GL (Fin 2) F} (hG : projectiveMap F b m hm heven h.left = ProjGenLinGroup.mk G)
    (A : SpecialLinearGroup (Fin 2) F) :
    h * SemidirectProduct.inl (specialInclusion F b m hm heven A) * h⁻¹ =
      SemidirectProduct.inl (specialInclusion F b m hm heven
        (matrixConjugation F G (fieldSL F h.right A))) := by
  rw [conj_inl, fieldAction_specialInclusion,
    conj_specialInclusion hG (matrixConjugation_toGL F G _)]

end CFSG.Wreathed.OriginalAllPrime.Sec11W
