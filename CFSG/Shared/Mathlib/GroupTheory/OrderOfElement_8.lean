module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime

namespace CFSG.KC.U42Syl

public theorem orderOf_five {G : Type*} [Group G] {x : G} (h5 : x ^ 5 = 1) (h1 : x ≠ 1) :
    orderOf x = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact orderOf_eq_prime h5 h1

end CFSG.KC.U42Syl
