module

import CFSG.RankThree.PartTwo.Sec19.Step1914Tri
import CFSG.RankThree.PartTwo.KFacts.K72SylowL3
public import CFSG.RankThree.PartTwo.Sec14.Item148MainProofLift
import CFSG.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.RankThree.PartTwo.Sec14

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec13
  CFSG.RankThree.LocalRank CFSG.GH74.GLS
open CFSG.Assembly.RankThreeEven (projSL projSU)

variable {G : Type} [Group G] [Finite G]

namespace Main148

theorem isSimpleGroup_of_eps {X : Type} [Group X] (hXp : Group.IsPerfect X) {p f : ℕ}
    [Fact p.Prime] (hf : 1 ≤ f)
    (h : (p ^ f % 3 = 2 ∧ Nonempty (X ≃* projSL 3 (GaloisField p f))) ∨
      (p ^ f % 3 = 1 ∧ 2 < p ^ f ∧ Nonempty (X ≃* projSU 3 p f))) :
    IsSimpleGroup X ∧ (∃ a b : X, a * b ≠ b * a) ∧ 3 ∣ Nat.card X := by
  have hs : IsSimpleGroup X ∧ 3 ∣ Nat.card X := by
    rcases h with ⟨-, ⟨φ⟩⟩ | ⟨-, hq, ⟨φ⟩⟩
    · have := Sec19.Step1914TriProof.isSimpleGroup_projSL_three_of_field (GaloisField p f)
      exact ⟨MulEquiv.isSimpleGroup φ, KFacts.three_dvd_card_of_mulEquiv_projSL φ⟩
    · have := Sec19.Step1914TriProof.isSimpleGroup_projSU_three_of_ne_two p f hf (by omega)
      exact ⟨MulEquiv.isSimpleGroup φ, KFacts.three_dvd_card_of_mulEquiv_projSU (by omega) φ⟩
  have : Nontrivial X := hs.1.toNontrivial
  exact ⟨hs.1, exists_ne_comm_of_isPerfect hXp, hs.2⟩

end Main148

open Main148

end CFSG.RankThree.PartTwo.Sec14
