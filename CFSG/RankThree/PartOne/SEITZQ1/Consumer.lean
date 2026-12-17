module

public import CFSG.RankThree.PartOne.SEITZQ1.Defs
public import CFSG.RankThree.PartOne.SEITZ12.Consumer
import CFSG.Shared.RankThree.PartOne.SEITZX.ReeSplit

public section

namespace CFSG.RankThree.PartOne.SEITZQ1

open CFSG CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree.ReeTag
  CFSG.RankThree.PartOne.SEITZ7 CFSG.RankThree.PartOne.SEITZ3 CFSG.RankThree.PartOne.K1214
  CFSG.RankThree.PartOne.CTP
open CFSG.RankThree.PartOne.Census3 (IsoLie)


section Main

set_option linter.unusedSectionVars false


theorem exc2F4NonsplitPhi2_of_ambient
    (hamb : ∀ (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K F4.prime], 1 ≤ m →
      Nat.card K = 2 ^ (2 * m + 1) → Phi2Ambient m K) :
    CFSG.RankThree.PartOne.SEITZ2.Exc2F4NonsplitPhi2 := by
  intro m K _ _ _ hnab hiso p hp hp5 hpd hP E hE hcard hinner
  left
  have : Fact p.Prime := ⟨hp⟩
  refine closure_fixUnion_eq_top_of_inner_equiv hnab (MulEquiv.refl K) (p := p) ?_ E hcard hinner
  intro E₁ hE₁ hcard₁
  have hE₁p : ∀ x ∈ E₁, x ^ p = 1 := fun x hx => elemPow_eq_one_of_isElementaryAbelian x hx
  exact phi2_closure_cenGen_eq_top_of_ambient hamb hiso hp hp5 hP E₁ hE₁p hcard₁

end Main

end CFSG.RankThree.PartOne.SEITZQ1
