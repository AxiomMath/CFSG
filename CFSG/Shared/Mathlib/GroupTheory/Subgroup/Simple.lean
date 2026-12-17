module

public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.Subgroup.Simple

namespace CFSG.GorensteinWalter.Helpers

public lemma center_eq_bot_of_noncommutative {G : Type*} [Group G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) : Subgroup.center G = ⊥ := by
  rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with h | h
  · exact h
  · obtain ⟨a, b, hab⟩ := hnonab
    exact (hab ((isMulCommutative_iff.mp (Subgroup.center_eq_top_iff.mp h)) a b)).elim

end CFSG.GorensteinWalter.Helpers
