module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Zify
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Tactic.Ring.RingNF

public section

namespace CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.Gomi1P

theorem gomiOdd_pow_four_sub_one_dvd_pow_four_mul (q j : ℕ) : q ^ 4 - 1 ∣ q ^ (4 * j) - 1 := by
  have := Nat.sub_dvd_pow_sub_pow (q ^ 4) 1 j
  simpa [← pow_mul] using this

theorem gomiOdd_pow_dvd_div_of_dvd_two_pow {X g k e : ℕ} (hg : g ∣ 2 ^ e)
    (hX : 2 ^ (k + e) ∣ X) : 2 ^ k ∣ X / g := by
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hg
  obtain ⟨m, rfl⟩ := hX
  have h1 : 2 ^ (k + e) * m = 2 ^ j * (2 ^ (k + e - j) * m) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [h1, Nat.mul_div_cancel_left _ (by positivity)]
  exact Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _

theorem gomiOdd_pow_dvd_div_of_odd {X g k : ℕ} (hgX : g ∣ X) (hg : Odd g)
    (hX : 2 ^ k ∣ X) : 2 ^ k ∣ X / g := by
  obtain ⟨m, hm⟩ := hgX
  have hg0 : 0 < g := hg.pos
  rw [hm, Nat.mul_div_cancel_left _ hg0]
  rw [hm] at hX
  exact (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hg)).dvd_of_dvd_mul_left hX

end CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.Gomi1P
