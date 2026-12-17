module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.FongLeviU4Model
public import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.Mathlib.Algebra.Group.Nat.Even
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Shared.Mathlib.Algebra.Ring.GeomSum

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.FongLevi
open CFSG.ClassicalGroups.UnitaryFlag

theorem two_le_pRank_three_of_isU4 {U : Type} [Group U] [Finite U] {n : ℕ} (_hn : 2 ≤ n)
    (hU : IsU4 U n) : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup U) := by
  obtain ⟨K, hK, h, ⟨e⟩⟩ := CFSG.Quasithin.H13.U4Par.exists_hypSU_equiv_of_lieModel hU
  let : Field K := hK
  have : Finite (hypSU h 2 0) := CFSG.Quasithin.H13.U4Par.finite_hypSU h
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have heq : CFSG.Open.pRank 3 (⊤ : Subgroup (hypSU h 2 0)) =
      CFSG.Open.pRank 3 (⊤ : Subgroup U) :=
    CFSG.SectionRank.pRank_top_eq_of_mulEquiv (by norm_num : 1 < 3) e
  have hbound : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup (hypSU h 2 0)) := by
    rcases Nat.even_or_odd n with hn' | hn'
    · exact hypSU_two_le_pRank_of_dvd_sub h (by norm_num : (3 : ℕ) ≠ 2)
        (three_dvd_two_pow_sub_one_of_even hn')
    · exact hypSU_two_le_pRank_of_dvd_add h (by norm_num : (3 : ℕ) ≠ 2)
        (three_dvd_two_pow_add_one hn')
  rw [heq] at hbound
  exact hbound

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
