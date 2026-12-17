module

public import CFSG.Quasithin.Background.F7Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.Quasithin

namespace SBc13

variable {Γ : Type*} [Group Γ]

theorem mem_normalizer_of_odd_of_two_conjugates {J : Subgroup Γ} {t : Γ}
    (ht : t ∉ Subgroup.normalizer (J : Set Γ))
    (hz : ∀ z : Γ, conjSub z J = J ∨ conjSub z J = conjSub t J) {y : Γ}
    (hy : Odd (orderOf y)) : y ∈ Subgroup.normalizer (J : Set Γ) := by
  rcases hz y with h1 | h1
  · exact mem_normalizer_of_conjSub_eq_self h1
  · refine mem_of_mul_self_mem hy (mem_normalizer_of_conjSub_eq_self ?_)
    rcases hz (y * t) with h2 | h2
    · rw [conjSub_mul, h1, ← conjSub_mul]
      exact h2
    · exfalso
      rw [conjSub_mul, ← h1, conjSub_inj] at h2
      exact ht (mem_normalizer_of_conjSub_eq_self (h1.symm.trans h2))

end SBc13

end CFSG.Quasithin
