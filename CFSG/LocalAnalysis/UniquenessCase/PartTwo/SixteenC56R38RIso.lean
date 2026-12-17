module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenC165OrdA
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.Data.Finset.Slice

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Open CFSG.Quasithin
open scoped MatrixGroups Matrix

namespace OmegaModel

variable {W : Type} [CommGroup W] (S : OmegaModel W)

theorem card_scalarSub_of_card_four (hK : Nat.card S.K = 4) : Nat.card (scalarSub S) = 3 := by
  have hinj := smulAutHom_injective S
  have hcard : Nat.card (scalarSub S) = Nat.card S.Kˣ :=
    Nat.card_congr (MonoidHom.ofInjective (f := smulAutHom S) hinj).toEquiv.symm
  rw [hcard, Nat.card_units S.K, hK]

theorem card_isoSub_of_card_four (hK : Nat.card S.K = 4) : Nat.card (isoSub S) = 7200 := by
  change Nat.card
    ((CFSG.MatrixModel.isometryCore (StatedQuadPlus 2 S.K)).map S.actHom) = 7200
  rw [Subgroup.card_map_of_injective S.actHom_injective]
  rw [card_isoCore_quadPlus S 1, hK, Finset.Icc_self, Finset.prod_singleton]
  norm_num

theorem card_scalarSub_sup_isoSub_of_card_four (hK : Nat.card S.K = 4) :
    Nat.card (scalarSub S ⊔ isoSub S : Subgroup (MulAut W)) = 3 * 7200 := by
  have hcomm : ∀ a ∈ scalarSub S, ∀ b ∈ isoSub S, a * b = b * a :=
    fun a ha b hb => scalarSub_commute S ha ((mem_isoSub_iff S).mp hb).1
  rw [CFSG.card_sup_of_comm hcomm (scalarSub_inf_isoSub S),
    card_scalarSub_of_card_four S hK, card_isoSub_of_card_four S hK]

end OmegaModel

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
