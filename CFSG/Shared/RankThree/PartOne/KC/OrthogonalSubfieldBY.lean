module

public import CFSG.RankThree.PartOne.KC.OrthogonalSubfieldFixed
import CFSG.Mathlib.Algebra.Group.End
import CFSG.RankThree.PartOne.KC.OrthogonalFieldDescent
import CFSG.RankThree.PartOne.KC.OrthogonalSubfieldBY
import CFSG.RankThree.SteinbergR3EOrthogonalCoprimeCyclic

namespace CFSG.SignalizerFunctorTheorem.CatalogBridge
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open scoped Pointwise
open CFSG.RankThree.PartOne.KCOrthogonalSubfield (IsExtension fieldAutT fieldPair subfieldDerivedImage coordinateQuadOdd_fieldAut coordinateQuadPlus_fieldAut coordinateQuadMinus_fieldAut)

public theorem congr_eq_fieldAutT {T : Type} [Group T] {K : Type} [Field K] {d : ℕ}
    {Q Q' : QuadraticForm K (Fin d → K)} (φ : T ≃* matrixProjectiveDerived Q)
    (Θ : matrixProjectiveDerived Q ≃* matrixProjectiveDerived Q') (f₁ : MulAut T)
    (U : similarityPairs Q) (hU : matrixProjectiveConjugationHom Q U = MulAut.congr φ f₁)
    (g' : similarityPairs Q') (hg'l : g'.val.left = 1) (hg'r : g'.val.right = U.val.right)
    (hΘ : ∀ x, Θ (matrixProjectiveConjugationHom Q U x) =
      matrixProjectiveConjugationHom Q' g' (Θ x))
    (hQσ : ∀ v, Q' (coordinateFieldMap d U.val.right v) = U.val.right (Q' v)) :
    MulAut.congr (φ.trans Θ) f₁ = fieldAutT Q' U.val.right hQσ := by
  have hg'eq : g' = fieldPair Q' U.val.right hQσ := Subtype.ext (SemidirectProduct.ext hg'l hg'r)
  refine congr_trans_eq φ Θ f₁ _ _ rfl fun x => ?_
  have h1 := hΘ x
  rw [hU, hg'eq] at h1
  exact h1

end CFSG.SignalizerFunctorTheorem.CatalogBridge
