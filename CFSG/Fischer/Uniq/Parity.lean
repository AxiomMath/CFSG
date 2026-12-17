module

public import CFSG.Fischer.Uniq.F23Local
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.Fischer

open CFSG.Blueprint.Fischer

variable {Y : Type} [Group Y] {F : Set Y}

theorem hasFixedPointProperty_of_odd (hF : Pair Y F) (hodd : Odd (Nat.card F)) :
    HasFixedPointProperty hF := by
  have := Pair.finite hF
  exact fun g hg _ _ => exists_fixed_of_odd hodd g hg

end CFSG.Fischer
