module

public import CFSG.Sporadic.Schreier.Co3CertBase
import CFSG.Sporadic.Co3
import CFSG.Sporadic.Schreier.Co3Order

namespace CFSG.EvenSmallLie.SympSix
open Subgroup
open CFSG.Sporadic.Schreier.Co3
open CFSG.Blueprint

public theorem co3P_isSimpleGroup
    : IsSimpleGroup co3P :=
  @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.Co3.isSimpleGroup_Co3 co3PermEquiv.symm

end CFSG.EvenSmallLie.SympSix

namespace CFSG.ComponentClassification.RankTwoSporadic.Co3
open Subgroup
open CFSG.Sporadic.Schreier.Co3

public theorem co3P_center_eq_bot : center ↥co3P = ⊥ := by
  have : IsSimpleGroup ↥co3P :=
    @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.Co3.isSimpleGroup_Co3 co3PermEquiv.symm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center ↥co3P) with h | h
  · exact h
  · exfalso
    let _ : CommGroup ↥co3P :=
      { (inferInstance : Group ↥co3P) with
        mul_comm := fun a b => mem_center_iff.mp (h ▸ mem_top b) a }
    have hp := IsSimpleGroup.prime_card (α := ↥co3P)
    rw [card_co3P] at hp
    exact absurd hp (by norm_num)

end CFSG.ComponentClassification.RankTwoSporadic.Co3
