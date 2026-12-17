module

public import Mathlib.FieldTheory.Finite.Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.ExcCross.Untw

theorem exists_inv_arith {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : ¬ p ∣ q)
    (he : orderOf ((q : ℕ) : ZMod p) = e) (s : ℤ) (k : ℕ)
    (hs : (s = 1 ∧ ¬ e ∣ k) ∨ (s = -1 ∧ e ∣ k)) :
    ∃ q' : ℕ, q * q' ≡ 1 [MOD p] ∧ ¬ (p : ℤ) ∣ (q' : ℤ) ^ k * s - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have he0 : 0 < e := he ▸ orderOf_natCast_pos hp hpq
  have hqe : (q : ZMod p) ^ e = 1 := by rw [← he]; exact pow_orderOf_eq_one _
  refine ⟨q ^ (e - 1), ?_, ?_⟩
  · refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
    rw [Nat.cast_mul, Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel he0, hqe, Nat.cast_one]
  · intro hdvd
    have h0 : (((q ^ (e - 1) : ℕ) : ℤ) ^ k * s - 1 : ℤ) = ((q : ℤ) ^ ((e - 1) * k)) * s - 1 := by
      push_cast
      rw [← pow_mul]
    rw [h0] at hdvd
    have h1 : ((q : ZMod p) ^ ((e - 1) * k)) * (s : ZMod p) = 1 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hdvd
      push_cast at this
      linear_combination this
    rcases hs with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
    · rw [Int.cast_one, mul_one] at h1
      have h2 : e ∣ (e - 1) * k := by
        have := orderOf_dvd_of_pow_eq_one h1
        rwa [he] at this
      apply hk
      have h3 : e ∣ e * k - (e - 1) * k := Nat.dvd_sub (dvd_mul_right e k) h2
      have h4 : e * k - (e - 1) * k = k := by
        obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [add_mul, one_mul]
        omega
      rwa [h4] at h3
    · obtain ⟨m, rfl⟩ := hk
      have h5 : (q : ZMod p) ^ ((e - 1) * (e * m)) = 1 := by
        rw [show (e - 1) * (e * m) = e * ((e - 1) * m) by ring, pow_mul, hqe, one_pow]
      rw [h5, Int.cast_neg, Int.cast_one, one_mul] at h1
      have h6 : ((2 : ℕ) : ZMod p) = 0 := by
        push_cast
        linear_combination -h1
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        ((ZMod.natCast_eq_zero_iff 2 p).1 h6))

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.WeakClosure.ExcCross.Untw
