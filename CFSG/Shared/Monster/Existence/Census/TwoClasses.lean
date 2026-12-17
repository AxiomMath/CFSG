module

public import CFSG.Monster.Existence.TwoA
import CFSG.Monster.Existence.Census.TwoClasses
import CFSG.Monster.Existence.ELevelBasic

namespace CFSG.Monster.Existence
open CFSG.Monster
open CFSG.Monster.Griess
open CFSG.Monster.Spin

public theorem isConj_tGriess_of_trace
    {g : MGriess} (hg : orderOf g = 2)
    (htr : LinearMap.trace ℚ SpaceB ((g : SpaceB ≃ₗ[ℚ] SpaceB) : SpaceB →ₗ[ℚ] SpaceB) = 4372) :
    IsConj tGriess g := by
  rcases (involution_classes_MGriess_of_Gmat Census.generated_group_two_involution_classes).1 g hg
    with h | h
  · have := trace_eq_of_isConj_MGriess h
    rw [trace_xGriess, htr] at this
    norm_num at this
  · exact h

end CFSG.Monster.Existence
