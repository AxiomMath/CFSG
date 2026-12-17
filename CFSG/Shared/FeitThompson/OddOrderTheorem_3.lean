module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Subgroup.Simple
import CFSG.FeitThompson.OddOrderTheorem
import Mathlib.GroupTheory.IsPerfect

namespace CFSG.Walter
variable {G : Type*} [Group G]

public theorem even_card_of_isSimpleGroup [Finite G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) : Even (Nat.card G) := by
  by_contra hodd
  have hsolv := CFSG.FeitThompson.isSolvable_of_odd_natCard _ (Nat.not_even_iff_odd.mp hodd)
  obtain ⟨a, b, hab⟩ := hnonab
  exact hab (IsSimpleGroup.comm_iff_isSolvable.mpr hsolv a b)

end CFSG.Walter

namespace CFSG.ClassicalInvolution.Balance

public theorem eq_top_of_perfect_of_odd_index {X : Type*} [Group X] [Finite X] (hX : commutator X = ⊤)
    (M : Subgroup X) [M.Normal] (hM : Odd M.index) : M = ⊤ := by
  have hodd : Odd (Nat.card (X ⧸ M)) := by rwa [← Subgroup.index_eq_card]
  have hsolv : Group.IsSolvable (X ⧸ M) := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
  have : Group.IsPerfect X := ⟨hX⟩
  have : Group.IsPerfect (X ⧸ M) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
  by_contra hne
  have : Nontrivial (X ⧸ M) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hs
    exact hne (QuotientGroup.subsingleton_iff.mp hs)
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial (X ⧸ M)
  rw [Group.IsPerfect.commutator_eq_top] at hlt
  exact lt_irrefl _ hlt

end CFSG.ClassicalInvolution.Balance
