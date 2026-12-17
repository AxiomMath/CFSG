module

public import CFSG.LocalAnalysis.ComponentInitial.LinearCoverModel
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagOrder

public section

namespace CFSG.Quasithin.H13.NQCore.L3Odd

open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open CFSG.Assembly.LowTwoRank
open scoped MatrixGroups

theorem exists_equiv_projectiveSL {L : Type} [Group L] {r : ℕ}
    (h : StatedClassicalModel L .PSL 3 r 1) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = r ∧
      Nonempty (L ≃* projectiveSL 3 K) := by
  obtain ⟨-, K, hK, hfin, hcard, ⟨e⟩⟩ := h
  exact ⟨K, hK, hfin, by rwa [pow_one] at hcard,
    ⟨(e.trans (projectiveSpecialLinearGroupEquivStatedProj 3 K).symm).trans
      (LinearCover.projectiveSpecialLinearEquivProjectiveSL 3 K)⟩⟩

theorem charP_of_natCard_eq {K : Type} [Field K] [Finite K] {r : ℕ} (hr : r.Prime)
    (hK : Nat.card K = r) : CharP K r := by
  have : Fact r.Prime := ⟨hr⟩
  have := Fintype.ofFinite K
  exact _root_.charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card]; exact hK)

end CFSG.Quasithin.H13.NQCore.L3Odd
