module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore
public import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection4.lemma_4_5_a
import CFSG.LocalAnalysis.SectionRank.SQT
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614H

open CFSG.Open Subgroup

variable {G : Type*} [Group G]

theorem coprime_three_of_isPGroup_two {A : Type*} [Group A] [Finite A] (h : IsPGroup 2 A) :
    Nat.Coprime 3 (Nat.card A) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp h
  rw [hn]
  exact Nat.Coprime.pow_right n (by norm_num)

theorem isCyclic_of_pRank_le_one [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Subgroup G} (hP : IsPGroup p P) (hrk : CFSG.Open.pRank p P ≤ 1) : IsCyclic P := by
  by_contra hnc
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (IsPGroup p P) := ⟨hP⟩
  obtain ⟨S, -, hScard, hSel⟩ := CFSG.lemma_4_5_a hp2 hnc
  have hel : IsElemAbelian p S :=
    (CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian p S).1 hSel
  have hel' : IsElemAbelian p (S.map P.subtype) := CFSG.SectionRank.isElemAbelian_map hel _
  have hcard : Nat.card (S.map P.subtype) = p ^ 2 := by
    rw [card_map_of_injective P.subtype_injective, hScard]
  have := CFSG.SectionRank.le_pRank hp.one_lt (map_subtype_le S) hel' hcard
  omega

theorem exists_orderOf_eq_two_pow {O : Subgroup G} (hO : IsPGroup 2 O) {g : G} {n : ℕ}
    (hg : g ^ 2 ^ n ∈ O) : ∃ k : ℕ, orderOf g = 2 ^ k := by
  obtain ⟨m, hm⟩ := hO ⟨g ^ 2 ^ n, hg⟩
  have h1 : g ^ 2 ^ (n + m) = 1 := by
    rw [pow_add, pow_mul]
    exact congrArg Subtype.val hm
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h1)
  exact ⟨k, hk⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614H
