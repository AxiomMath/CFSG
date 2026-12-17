module

public import CFSG.RankThree.PartTwo.Sec14.Ronan148WA5Normal
import CFSG.RankThree.PartTwo.Sec14.Ronan148VDelta
import CFSG.RankThree.PartTwo.Sec14.Ronan148JNA6
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155NO

open CFSG CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec14
open scoped commutatorElement

private theorem prime_eq_two_three_five_of_dvd {p n a b c : ℕ} (hp : p.Prime)
    (hn : n = 2 ^ a * 3 ^ b * 5 ^ c) (h : p ∣ n) : p = 2 ∨ p = 3 ∨ p = 5 := by
  subst hn
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (hp.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_five).mp
      (hp.dvd_of_dvd_pow h)))

theorem typeFacts_of_prod148 {T : Type*} [Group T] [Finite T]
    (hT : IsCentralProductA6Covers T ∨ IsA6CoverTimesA5 T ∨
      Nonempty (T ≃* alternatingGroup (Fin 5) × alternatingGroup (Fin 5))) :
    25 ∣ Nat.card T ∧ (∀ p : ℕ, p.Prime → p ∣ Nat.card T → p = 2 ∨ p = 3 ∨ p = 5) ∧
      Ronan148W.NoNormal3 T := by
  have hcard : Nat.card T = 388800 ∨ Nat.card T = 64800 ∨ Nat.card T = 3600 := by
    rcases hT with hcp | ha5 | hne
    · exact Or.inl (Ronan148V.card_of_isCentralProductA6Covers hcp)
    · exact Or.inr (Or.inl (Liebeck1515.card_of_isA6CoverTimesA5 ha5))
    · obtain ⟨e⟩ := hne
      refine Or.inr (Or.inr ?_)
      rw [Nat.card_congr e.toEquiv, Nat.card_prod,
        KFacts.KS14.card_alternatingGroup_five_seven_ten.1]
  refine ⟨?_, ?_, ?_⟩
  · rcases hcard with h | h | h <;> rw [h] <;> norm_num
  · intro p hp hdvd
    rcases hcard with h | h | h <;> rw [h] at hdvd
    · exact prime_eq_two_three_five_of_dvd (a := 6) (b := 5) (c := 2) hp (by norm_num) hdvd
    · exact prime_eq_two_three_five_of_dvd (a := 5) (b := 4) (c := 2) hp (by norm_num) hdvd
    · exact prime_eq_two_three_five_of_dvd (a := 4) (b := 2) (c := 2) hp (by norm_num) hdvd
  · rcases hT with hcp | ha5 | hne
    · exact Ronan148W.noNormal3_of_isCentralProductA6Covers hcp
    · exact Liebeck1515.noNormal3_of_isA6CoverTimesA5 ha5
    · obtain ⟨e⟩ := hne
      exact Ronan148W.noNormal3_congr e.symm Ronan148W.noNormal3_alternating_five_sq

end CFSG.RankThree.PartTwo.Sec15.Sylow155NO
