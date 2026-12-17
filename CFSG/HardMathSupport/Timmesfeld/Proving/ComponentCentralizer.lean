module

public import CFSG.Assembly.Subnormal

public section

namespace CFSG.HardMathSupport.Timmesfeld.Proving

open CFSG.Open

variable {G : Type*} [Group G]

theorem isComponentOf_inf_of_le {L K C : Subgroup G} (hL : IsComponentOf L K) (hLC : L ≤ C) :
    IsComponentOf L (K ⊓ C) := by
  obtain ⟨hLK, hsub, hq⟩ := hL
  refine ⟨le_inf hLK hLC, ?_, hq⟩
  have h := IsSubnormal.inf hsub C
  rwa [inf_eq_left.mpr hLC] at h

end CFSG.HardMathSupport.Timmesfeld.Proving

end
