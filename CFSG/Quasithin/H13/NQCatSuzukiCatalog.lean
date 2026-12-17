module

public import CFSG.RankThree.Chevalley.ExceptionalModelOrderThree
public import CFSG.RankThree.PartTwo.KFacts.KS14SzRee
public import CFSG.RankThree.PartTwo.KFacts.KS14SzClassical
public import CFSG.RankThree.OddKernel.SporadicKernelTh
public import CFSG.LocalAnalysis.EvenSmallLie.SympSix.Child3SelOrders
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.Quasithin.H13.NQCat

open CFSG.Blueprint

theorem sporadic_models_order_divisible_by_three
    {T : Type} [Group T] [Finite T] [Nontrivial T] (h : NativeSporadic.SporadicRep T) :
    3 ∣ Nat.card T := by
  obtain ⟨s, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv]
  by_cases hTh : s = .Th
  · subst hTh
    change 3 ∣ Nat.card NativeSporadic.Th
    rw [CFSG.Sporadic.Th.card_nativeTh_kernel]
    norm_num
  by_cases hM : s = .M
  · subst hM
    change 3 ∣ Nat.card NativeSporadic.M
    have hnt : Nontrivial NativeSporadic.M := e.symm.toEquiv.nontrivial
    obtain ⟨E, -, hE⟩ := SectionRank.M_nontrivial_elementary_three_rank_four hnt
    have hdvd := Subgroup.card_subgroup_dvd_card E
    rw [hE] at hdvd
    exact (dvd_pow_self 3 (by norm_num)).trans hdvd
  rw [EvenSmallLie.Child3.card_carrier s hTh hM]
  cases s <;> first
    | exact absurd rfl hTh
    | exact absurd rfl hM
    | norm_num [EvenSmallLie.Child3.sporadicCard, CFSG.Open.monsterBabyOrder]

theorem catalog_prime_to_three_simple_groups_are_exact_Suzuki_models
    (J : Type) [Group J] [Finite J] [IsSimpleGroup J] (hnab : ∃ a b : J, a * b ≠ b * a)
    (hcat : Catalog J) (h3 : ¬ 3 ∣ Nat.card J) :
    ∃ a : ℕ, 1 ≤ a ∧ (∃ (k : Type) (_ : Field k) (_ : Finite k), Nat.card k = 2 ^ (2 * a + 1) ∧
      Nonempty (J ≃* suzukiGroup a k)) ∧ SuzukiModel J 2 (2 * a + 1) := by
  rcases hcat with ⟨p, -, ⟨e⟩⟩ | ⟨n, hn, ⟨e⟩⟩ | ⟨t, n, p, f, hm⟩ |
      (⟨t, p, f, -, hm⟩ | ⟨t, p, f, -, hm⟩ | ⟨p, f, -, a, ha, k, hk, hkf, rfl, hcard, ⟨e⟩⟩) | hs
  · obtain ⟨x, y, hxy⟩ := hnab
    exact absurd (e.injective (by rw [map_mul, map_mul, mul_comm])) hxy
  · refine absurd ?_ h3
    rw [Nat.card_congr e.toEquiv]
    exact three_dvd_card_alternatingGroup (by omega)
  · exact absurd (RankThree.PartTwo.KFacts.KS14.classicalModel_exists_orderOf_eq_three hm).2 h3
  · exact absurd (RankThree.Chevalley.Chevalley_exceptional_models_order_divisible_by_three J t p f
      hm) h3
  · exact absurd (RankThree.PartTwo.KFacts.KS14.three_dvd_card_of_reeTitsModel hm) h3
  · exact ⟨a, ha, ⟨k, hk, hkf, hcard, ⟨e⟩⟩, rfl, a, ha, k, hk, hkf, rfl, hcard, ⟨e⟩⟩
  · exact absurd (sporadic_models_order_divisible_by_three hs) h3

end CFSG.Quasithin.H13.NQCat
