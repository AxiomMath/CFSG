module

public import CFSG.OddTranspositions.HypothesisC
public import CFSG.Quasithin.Background.A3ComponentsQuotient
import CFSG.OddTranspositions.HalphaQuotient
import CFSG.OddTranspositions.WidthSylow

namespace CFSG.OddTranspositions.PartThree
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {D : Set G}

public theorem center_Hbar_eq_bot (hC : HypothesisC D) :
    Subgroup.center (Halpha D hC.alpha ⧸ CFSG.solvableRadical (Halpha D hC.alpha)) = ⊥ := by
  have h1 := center_le_solvableRadical
    (Halpha D hC.alpha ⧸ CFSG.solvableRadical (Halpha D hC.alpha))
  rw [solvableRadical_quotient_H hC] at h1
  exact le_bot_iff.mp h1

end CFSG.OddTranspositions.PartThree
