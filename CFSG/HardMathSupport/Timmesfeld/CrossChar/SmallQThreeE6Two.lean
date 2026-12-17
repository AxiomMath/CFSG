module

public import CFSG.HardMathSupport.Timmesfeld.CrossChar.SmallQThreeE6TwoBalance
import CFSG.Mathlib.Algebra.Field.ZMod

public section

set_option linter.unusedSectionVars false

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar.SmallQ3E6

open CFSG.Open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
open CFSG.StandardType.TableBExc.E6Three CFSG.HardMathSupport.Solomon.LocalBalance

variable {K : Type} [Field K] [Finite K]

theorem innerOneBalanceThree_E6_two_of_fusion (hK : Nat.card K = 2)
    (hfus : ∀ x : adjointGroup .E6 K, x ^ 3 = 1 → x ≠ 1 → ∃ c : adjointGroup .E6 K,
      c * x * c⁻¹ = uE6Two 0 ∨ c * x * c⁻¹ = uE6Two 0 * uE6Two 3 ∨
        c * x * c⁻¹ = uE6Two 0 * uE6Two 2 * uE6Two 3) :
    InnerOneBalanceThree (adjointGroup .E6 K) := by
  have : CharP K 2 := charP_two_of_card_two hK
  have : Finite (adjointGroup .E6 K) := generated_group_finite .E6 K
  refine SmallQ3.innerOneBalanceThree_of_toral
    (mulAut_conj_injective_adjointGroup (τ := Tag.E6) (K := K))
    {uE6Two 0, uE6Two 0 * uE6Two 3, uE6Two 0 * uE6Two 2 * uE6Two 3} ?_ ?_ ?_
  · intro s hs3 hs1
    obtain ⟨c, hc⟩ := hfus s hs3 hs1
    refine ⟨c, ?_⟩
    rcases hc with h | h | h <;> simp [h]
  · rintro t (rfl | rfl | rfl)
    · exact gLAPPrimeCoreOf_centralizer_u0 hK
    · exact gLAPPrimeCoreOf_centralizer_u0u3 hK
    · exact gLAPPrimeCoreOf_centralizer_u0u2u3 hK
  · rintro t (rfl | rfl | rfl) α hα
    · exact mem_innerAut_of_fix_u0 hK α hα
    · exact mem_innerAut_of_fix_u0u3 hK α hα
    · exact mem_innerAut_of_fix_u0u2u3 hK α hα

end CFSG.HardMathSupport.Timmesfeld.CrossChar.SmallQ3E6
