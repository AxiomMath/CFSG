module

public import CFSG.ClassicalGroups.Unitary.Simple
import CFSG.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.HardMathSupport.Curtis.Coordinator.AnisoE7

open CFSG.Assembly.LowTwoRank

theorem exists_noncommuting_statedProj_statedSU (K : Type) [Field K] [Finite K] (p f : ℕ)
    [Fact p.Prime] (hK : Nat.card K = (p ^ f) ^ 2) (n : ℕ) (hn : 3 ≤ n)
    (hnq : (n, p ^ f) ≠ (3, 2)) :
    ∃ a b : StatedProj (StatedSU n (p ^ f) K), a * b ≠ b * a := by
  have hs := CFSG.ClassicalGroups.Unitary.isSimpleGroup_statedProj_statedSU K p f hK n hn hnq
  have := hs.toNontrivial
  exact orth_exists_noncomm_of_surjective
    (CFSG.ClassicalGroups.Unitary.isPerfect_statedSU hK hn hnq)
    (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

end CFSG.HardMathSupport.Curtis.Coordinator.AnisoE7
