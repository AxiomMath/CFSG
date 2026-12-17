module

public import CFSG.LieType.SeitzGeneration.ExtSeitzReeF4Phi4
public import CFSG.RankThree.PartOne.SEITZQ1.AmbientPlane
public import CFSG.RankThree.PartOne.SEITZQ1.Defs
import CFSG.Shared.RankThree.PartOne.SEITZQ1.AmbientPlane
import CFSG.Shared.RankThree.PartOne.SEITZX.ReeSplit

public section

namespace CFSG.LieType.SeitzGeneration

open CFSG CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.LieType.Ree.ReeTag CFSG.RankThree.PartOne CFSG.RankThree.PartOne.SEITZ7
  CFSG.RankThree.PartOne.SEITZ3 CFSG.RankThree.PartOne.SEITZQ1 CFSG.RankThree.PartOne.K1214
  CFSG.RankThree.PartOne.CTP
open CFSG.RankThree.PartOne.Census3 (IsoLie)


section Main


theorem extSeitzAtInnerFor_reeF4_phi2 (m : ℕ) :
    ExtSeitzAtInnerFor (.reeF4 m) fun p => p ∣ 2 ^ (2 * m + 1) + 1 := by
  intro K _ _ _ hnab hiso p hp hp5 hpd hP E hE hcard hinner
  left
  have : Fact p.Prime := ⟨hp⟩
  refine closure_fixUnion_eq_top_of_inner_equiv hnab (MulEquiv.refl K) (p := p) ?_ E hcard hinner
  intro E₁ hE₁ hcard₁
  have hE₁p : ∀ x ∈ E₁, x ^ p = 1 := fun x hx => elemPow_eq_one_of_isElementaryAbelian x hx
  exact SEITZQ1.phi2_closure_cenGen_eq_top_of_ambient
    (fun _ K _ _ _ hm hK => SEITZQ1.phi2Ambient_of_card hm K hK) hiso hp hp5 hP E₁ hE₁p hcard₁

end Main

end CFSG.LieType.SeitzGeneration
