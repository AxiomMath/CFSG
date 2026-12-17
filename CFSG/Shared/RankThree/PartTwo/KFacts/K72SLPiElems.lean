module

public import CFSG.RankThree.PartTwo.Sec4.Vocabulary
import CFSG.RankThree.PartTwo.KFacts.K72SLPiElems

namespace CFSG.RankThree.PartTwo.Sec13
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4 (slPi glPi PiField ModThree)
open scoped commutatorElement

public theorem card_center_of_isSLThreePi {X : Type} [Group X] (hX : Sec4.IsSLThreePi X) :
    Nat.card (Subgroup.center X) = 3 := by
  obtain ⟨q, K, _, _, hcase⟩ := hX
  have hcenter : ∀ {Y : Type} [Group Y] (e : X ≃* Y),
      Nat.card (Subgroup.center X) = Nat.card (Subgroup.center Y) := by
    intro Y _ e
    rw [← Subgroup.map_center_eq e, Subgroup.card_map_of_injective e.injective]
  have := Fintype.ofFinite K
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  have : Fact (ringChar K).Prime := ⟨hp⟩
  have hnc : Nat.card K = ringChar K ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card, hn]
  rcases hcase with ⟨hK, hq, ⟨e⟩⟩ | ⟨hK, hq, ⟨e⟩⟩
  · have hpf : PiField true (ringChar K) n K := ⟨hp, n.2, hnc⟩
    have hq' : ModThree true (ringChar K ^ (n : ℕ)) := by
      change ringChar K ^ (n : ℕ) % 3 = 1
      rw [← hnc, hK]
      exact hq
    rw [hcenter e]
    exact KFacts.card_center_slPi hpf hq'
  ·
    have hqd : q ∣ ringChar K ^ (n : ℕ) := ⟨q, by rw [← hnc, hK, sq]⟩
    obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).mp hqd
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0, pow_zero] at hm
        rw [hm] at hq
        norm_num at hq
      · exact h0
    have hpf : PiField false (ringChar K) m K := ⟨hp, hm1, by
      rw [hK, hm]
      rfl⟩
    have hq' : ModThree false (ringChar K ^ m) := by
      change ringChar K ^ m % 3 = 2
      rw [← hm]
      exact hq
    rw [hcenter e]
    have h := KFacts.card_center_slPi hpf hq'
    rw [← hm] at h
    exact h

end CFSG.RankThree.PartTwo.Sec13
