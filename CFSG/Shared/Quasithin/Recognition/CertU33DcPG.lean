module

public import CFSG.Quasithin.Recognition.CertU33DcPG
import CFSG.Quasithin.Recognition.CertU33Simple

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open scoped Matrix

public theorem sixteenC8SpinG2_center_u33G :
    Subgroup.center U33G = ⊥ := by
  have : IsSimpleGroup U33G := isSimpleGroup_u33Pres
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center U33G) with h | h
  · exact h
  · exfalso
    let _ : CommGroup U33G := Group.commGroupOfCenterEqTop h
    have hprime := IsSimpleGroup.prime_card (α := U33G)
    rw [card_u33Pres] at hprime
    norm_num at hprime

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
