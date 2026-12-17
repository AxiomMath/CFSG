module

public import CFSG.RankThree.PartTwo.Sec4.T444.Item434SmallTwoIIISp62Check
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import Certificates.Certificate899102

namespace CFSG.RankThree.PartTwo.Sec21.FF81.Sp6Transv
open CFSG.RankThree.PartTwo.Census.Carrier.Sp6Two
open CFSG.RankThree.PartTwo.Sec4.Item434SmallTwoIII
open CFSG.RankThree.PartTwo.Sec4.Item434Kit

public theorem single_of_card {y : H6} (hy : y ∈ baseA zH)
    (hc : Nat.card (Subgroup.centralizer {y}) = 2160) :
    ∃ (p : Fin 3) (k : ℕ), (k = 1 ∨ k = 2) ∧ y = zH p ^ k := by
  obtain ⟨v, rfl⟩ := (mem_baseA_iff wreathFacts_zH).mp hy
  have hv : vecElt zH v = zH 0 ^ (v 0).val * zH 1 ^ (v 1).val * zH 2 ^ (v 2).val := rfl
  have hval : ∀ i, (v i).val < 3 := fun i => ZMod.val_lt _
  set a := (v 0).val
  set b := (v 1).val
  set c := (v 2).val
  have h2 : ([a, b, c].filter (· != 0)).length ≠ 2 := by
    intro h2
    obtain ⟨g, hg⟩ := Certificates.certificate899102.2.2.2.1 a (hval 0) b (hval 1) c (hval 2) h2
    rw [hv, hg, Sp6Levi.card_cen_conj, ← aElt_three, ← centSub_eq, card_centSub] at hc
    exact absurd hc (by decide)
  have h3 : ([a, b, c].filter (· != 0)).length ≠ 3 := by
    intro h3
    obtain ⟨g, hg⟩ := Certificates.certificate899102.2.2.2.2 a (hval 0) b (hval 1) c (hval 2) h3
    rw [hv, hg, Sp6Levi.card_cen_conj, ← Sp6Levi.vecElt_one_one_one] at hc
    have hdvd := Subgroup.card_dvd_of_le Sp6Levi.wreathW_le_cen
    rw [card_wreathW_zH, hc] at hdvd
    exact absurd hdvd (by decide)
  rw [hv] at hc ⊢
  have h0 : ([a, b, c].filter (· != 0)).length ≠ 0 := by
    intro h0
    have ha : a = 0 ∧ b = 0 ∧ c = 0 := by
      simp only [List.filter_cons, List.filter_nil] at h0
      split_ifs at h0 with h1 h2 h3; simp_all
    obtain ⟨ha, hb, hc'⟩ := ha
    rw [ha, hb, hc', pow_zero, pow_zero, pow_zero, one_mul, one_mul,
      centralizer_one_eq_top, Subgroup.card_top, card_H6] at hc
    exact absurd hc (by decide)
  have key : ∀ a' < 3, ∀ b' < 3, ∀ c' < 3, ([a', b', c'].filter (· != 0)).length ≠ 0 →
      ([a', b', c'].filter (· != 0)).length ≠ 2 → ([a', b', c'].filter (· != 0)).length ≠ 3 →
      (b' = 0 ∧ c' = 0 ∧ (a' = 1 ∨ a' = 2)) ∨ (a' = 0 ∧ c' = 0 ∧ (b' = 1 ∨ b' = 2)) ∨
        (a' = 0 ∧ b' = 0 ∧ (c' = 1 ∨ c' = 2)) := by
    intro a' ha' b' hb' c' hc'
    interval_cases a' <;> interval_cases b' <;> interval_cases c' <;> decide
  rcases key a (hval 0) b (hval 1) c (hval 2) h0 h2 h3 with ⟨hb, hc', ha⟩ | ⟨ha, hc', hb⟩ |
    ⟨ha, hb, hc'⟩
  · exact ⟨0, a, ha, by rw [hb, hc', pow_zero, pow_zero, mul_one, mul_one]⟩
  · exact ⟨1, b, hb, by rw [ha, hc', pow_zero, pow_zero, one_mul, mul_one]⟩
  · exact ⟨2, c, hc', by rw [ha, hb, pow_zero, pow_zero, one_mul, one_mul]⟩

end CFSG.RankThree.PartTwo.Sec21.FF81.Sp6Transv
