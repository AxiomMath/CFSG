module

public import CFSG.LocalAnalysis.StandardType.GGIOneExcTwE6
public import CFSG.LocalAnalysis.StandardType.GGTableBTwE6PerBstar
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.StandardType

namespace IOneExcOuter

end IOneExcOuter

section Certs


theorem ggTwE6OuterPowInput_holds : GGTwE6OuterPowInput := by
  intro K _ _ n p hn hK hp hpd φ hφ hnI
  by_contra hpn
  exact hnI (TwE6Per.mem_recipeI_of_pow_eq_one hn hK hp
    (prime_ne_two_of_dvd_two_pow_add_one hn hpd) hpn hφ)

end Certs

end CFSG.StandardType
