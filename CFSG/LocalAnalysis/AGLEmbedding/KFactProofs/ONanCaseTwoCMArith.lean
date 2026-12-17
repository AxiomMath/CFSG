module

public import CFSG.Open.Defs
import CFSG.Mathlib.Data.Nat.Init

public section

namespace CFSG.AGLEmbedding

open CFSG.Open

theorem pow_dvd_ordA (n q : ℕ) (hn : 1 ≤ n) : q ^ (n * (n + 1) / 2) ∣ ordA n q := by
  unfold ordA
  refine dvd_mul_div_of_dvd ?_
  refine (Nat.gcd_dvd_right _ _).trans ?_
  refine (Nat.sub_one_dvd_pow_sub_one q 2).trans ?_
  exact Finset.dvd_prod_of_mem (fun i => q ^ i - 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)

theorem pow_dvd_ordTwistedA (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    q ^ (n * (n + 1) / 2) ∣ ordTwistedA n q := by
  unfold ordTwistedA
  refine dvd_mul_div_of_dvd ?_
  refine (Nat.gcd_dvd_right _ _).trans ?_
  have h2 : (q ^ 2 - (-1 : ℤ) ^ 2).toNat = q ^ 2 - 1 := by
    have : (q : ℤ) ^ 2 - (-1) ^ 2 = ((q ^ 2 - 1 : ℕ) : ℤ) := by
      have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
      push_cast [Nat.cast_sub this]
      ring
    rw [this, Int.toNat_natCast]
  have hd : q + 1 ∣ q ^ 2 - 1 := by
    refine ⟨q - 1, ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : (k + 1) ^ 2 = (k + 1 + 1) * k + 1 := by ring
    rw [this, Nat.add_sub_cancel]
  refine hd.trans ?_
  rw [← h2]
  exact Finset.dvd_prod_of_mem (fun i => (((q : ℕ) : ℤ) ^ i - (-1 : ℤ) ^ i).toNat)
    (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)

theorem pow_dvd_ordBC (n q : ℕ) (hn : 1 ≤ n) : q ^ (n * n) ∣ ordBC n q := by
  unfold ordBC
  refine dvd_mul_div_of_dvd ?_
  refine (Nat.gcd_dvd_right _ _).trans ?_
  refine (Nat.sub_one_dvd_pow_sub_one q (2 * 1)).trans ?_
  exact Finset.dvd_prod_of_mem (fun i => q ^ (2 * i) - 1) (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)

end CFSG.AGLEmbedding
