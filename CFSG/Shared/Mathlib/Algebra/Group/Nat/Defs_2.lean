module

public import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Nat.Init

namespace CFSG

public theorem bmS_shl (k : Nat) : Nat.shiftLeft (nat_lit 1) k = 2 ^ k := Nat.one_shiftLeft k

end CFSG

namespace CFSG.KS.ON

public theorem shr4 (W k : Nat) : W >>> (4 * k) = W / 16 ^ k := by
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

end CFSG.KS.ON

namespace CFSG.KC.SHatClosed

public theorem _root_.CertificateChecks.KernelSporSch.RuB1K.lt_pow_of_shift {x M : Nat} (h : Nat.shiftRight x M = 0) : x < 2 ^ M := by
  change x >>> M = 0 at h
  rw [Nat.shiftRight_eq_div_pow] at h
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos M)).1 h

end CFSG.KC.SHatClosed

namespace CFSG.KC.SlpM

public theorem chk_shr (c : Nat) : Nat.shiftRight c 1 = c / 2 := by
  change c >>> 1 = _
  rw [Nat.shiftRight_eq_div_pow, pow_one]

end CFSG.KC.SlpM

namespace CFSG

public theorem four_pow (n : ℕ) : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
  rw [pow_mul]
  rfl

end CFSG

namespace CFSG

public theorem _root_.CFSG.RankThree.PartTwo.Sec13.K135GL12.gl12kE_add_one_dvd (q : ℕ) : q + 1 ∣ q ^ 2 - 1 :=
  ⟨q - 1, by rw [← one_pow 2, Nat.sq_sub_sq, one_pow]⟩

end CFSG

namespace CFSG

public theorem toNat_ofNat_lt {x : Nat} (hx : x < 2 ^ 32) : (UInt32.ofNat x).toNat = x := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hx]

end CFSG

namespace CFSG.KC.MiscCoset.Act

public theorem testBit_one_shiftLeft (p q : ℕ) : (Nat.shiftLeft 1 p).testBit q = true ↔ q = p := by
  have e : Nat.shiftLeft 1 p = 2 ^ p := by
    rw [← one_mul (2 ^ p), ← Nat.shiftLeft_eq]
    rfl
  rw [e, Nat.testBit_two_pow, decide_eq_true_iff, eq_comm]

end CFSG.KC.MiscCoset.Act

namespace CFSG.KS.HNLocal.GatPf

public theorem mod_div_mod (a n m k : Nat) (h : m + k ≤ n) :
    a % 2 ^ n / 2 ^ m % 2 ^ k = a / 2 ^ m % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < k
  · have : i + m < n := by omega
    simp [hi, this]
  · simp [hi]

end CFSG.KS.HNLocal.GatPf

namespace CFSG.KC.KDenseP.ListAux

public theorem M_eq (n : ℕ) : Nat.sub (Nat.shiftLeft 1 n) 1 = 2 ^ n - 1 := by
  change 1 <<< n - 1 = _
  rw [Nat.one_shiftLeft]

end CFSG.KC.KDenseP.ListAux

namespace CFSG

public theorem blt_bit (m j : Nat) :
    Nat.blt (nat_lit 0) (Nat.land m (Nat.shiftLeft (nat_lit 1) j)) = m.testBit j := by
  change Nat.blt 0 (m &&& 1 <<< j) = _
  have e : m &&& 1 <<< j = if m.testBit j then 2 ^ j else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases e : j = i
    · subst e
      cases h : m.testBit j <;> simp [Nat.testBit_two_pow_self]
    · cases h : m.testBit j <;> simp [e, Nat.testBit_two_pow_of_ne e]
  rw [e]
  cases m.testBit j
  · rfl
  · simp only [↓reduceIte]
    exact Nat.blt_eq.mpr (Nat.two_pow_pos j)

end CFSG

namespace CFSG.KC.Fi22Snd

public theorem beq_bit (y i : Nat) :
    Nat.beq (Nat.land (Nat.shiftRight y i) (nat_lit 1)) (nat_lit 1) = y.testBit i := by
  have h : Nat.land (Nat.shiftRight y i) (nat_lit 1) = y / 2 ^ i % 2 := by
    change (y >>> i) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rw [h, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with h0 | h1
  · rw [h0]
    rfl
  · rw [h1]
    rfl

end CFSG.KC.Fi22Snd
