module

public import CFSG.ClassicalGroups.UnitaryFlag.SplitTorus
import CFSG.GroupTheory.WeirSylow.FieldTorus

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial

public theorem exists_split_torus_u6 {f r : ℕ} {L : Type} [Field L] [Finite L]
    (h : UnitaryFieldData 2 f L) (hf1 : 1 ≤ f) (hr : r.Prime) (hr5 : 5 ≤ r)
    (hrd : r ∣ 2 ^ f - 1) :
    ∃ (μ : Subgroup Lˣ) (_hμ : SplitInv h μ),
      Nat.card μ = r ^ (2 ^ f - 1).factorization r ∧ Odd (Nat.card μ) := by
  have hr2 : r ≠ 2 := by omega
  have hq1 : 1 < 2 ^ f := by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf1
  have hqsub : 2 ^ f - 1 ≠ 0 := by omega
  set a : ℕ := (2 ^ f - 1).factorization r with ha
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact (hr.dvd_iff_one_le_factorization hqsub).1 hrd
  have hdvd : r ^ a ∣ 2 ^ f - 1 := by
    rw [ha]
    exact (hr.pow_dvd_iff_le_factorization hqsub).2 le_rfl
  have hdvdq : r ^ a ∣ Nat.card L - 1 := by
    rw [h.card, show 2 * f = f * 2 by ring, pow_mul]
    have hsq : (2 ^ f) ^ 2 - 1 = (2 ^ f - 1) * (2 ^ f + 1) := by
      rw [mul_comm, ← Nat.sq_sub_sq (2 ^ f) 1, one_pow]
    rw [hsq]
    exact dvd_mul_of_dvd_left hdvd _
  obtain ⟨ζ, hζ⟩ := CFSG.GroupTheory.WeirSylow.exists_units_orderOf_eq (L := L) hdvdq
  refine ⟨Subgroup.zpowers ζ, ?_, ?_, ?_⟩
  · exact splitInv_zpowers h (d := r ^ a) (Nat.one_lt_pow (by omega) hr.one_lt)
      (by rw [← hζ]; exact pow_orderOf_eq_one ζ) hdvd
  · rw [Nat.card_zpowers, hζ]
  · rw [Nat.card_zpowers, hζ]
    exact (hr.odd_of_ne_two hr2).pow

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
