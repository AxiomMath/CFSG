module

public import CFSG.ClassicalInvolution.Balance.StrongPowSuBlocks
import CFSG.LocalAnalysis.StandardType.GGQTwoSU34Aux7

namespace CFSG.StandardType.QTwo
open CFSG.ClassicalInvolution.Phan
open CFSG.ClassicalInvolution.Balance.StrongBalance.Unitary
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem qTwoS34_sup_eq (hK : Nat.card K = 4) {N : ℕ} {A B : Finset (Fin N)}
    (hA : A.card = 3) (hB : B.card = 3) (hAB : (A ∪ B).card = 4) :
    coordBlockSU K 2 1 A ⊔ coordBlockSU K 2 1 B = coordBlockSU K 2 1 (A ∪ B) :=
  qTwoS34_eq_of_card_ge
    (sup_le (ggQTwoDUnitSix_coordBlockSU_mono Finset.subset_union_left)
      (ggQTwoDUnitSix_coordBlockSU_mono Finset.subset_union_right))
    (qTwoS34_isQuasisimple_coordBlockSU hK (J := A ∪ B) hAB)
    (qTwoS34_center_card_le_three hK hAB)
    (by rw [natCard_coordBlockSU, hAB, card_Su_four hK])
    (qTwoS34_card_sup_ge hK hA hB hAB)

end CFSG.StandardType.QTwo
