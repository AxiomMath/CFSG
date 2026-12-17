module

public import CFSG.RankThree.Native.DerivedGenerators
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.FieldTheory.Finite.Basic

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.I1434Exc

public theorem orderOf_five_cases {q : ℕ} (hq : ¬ 5 ∣ q) :
    orderOf (q : ZMod 5) = 1 ∨ orderOf (q : ZMod 5) = 2 ∨ orderOf (q : ZMod 5) = 4 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hq0 : (q : ZMod 5) ≠ 0 := fun h => hq ((ZMod.natCast_eq_zero_iff q 5).1 h)
  have h4 : orderOf (q : ZMod 5) ∣ 4 := ZMod.orderOf_dvd_card_sub_one hq0
  obtain ⟨e, he⟩ : ∃ e, orderOf (q : ZMod 5) = e := ⟨_, rfl⟩
  rw [he] at h4 ⊢
  have hle : e ≤ 4 := Nat.le_of_dvd (by norm_num) h4
  interval_cases e
  all_goals first
    | exact absurd h4 (by decide)
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.I1434Exc
