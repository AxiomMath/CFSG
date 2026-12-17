module

public import Init.Data.Nat.Basic
public import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Nat.Lemmas

namespace CFSG.KS.ON

public theorem land_one_beq (y : Nat) : Nat.beq (Nat.land y 1) 1 = y.testBit 0 := by
  change Nat.beq (y &&& 1) 1 = _
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one y with h | h <;> rw [h] <;> rfl

end CFSG.KS.ON

namespace CFSG.ExcExtK

public theorem land_one_bit (c t : Nat) :
    Nat.land (Nat.shiftRight c t) 1 = if c.testBit t then 1 else 0 := by
  change c >>> t &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ t) with h | h <;> simp [h]

end CFSG.ExcExtK

namespace CFSG

public theorem testBit_one_shift (k w : Nat) : (1 <<< k).testBit w = true ↔ w = k := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
  exact eq_comm

end CFSG

namespace CertificateChecks.KernelAP.ParFoldL

public theorem xor_mod_two (a b : Nat) : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
  have h := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hx | hx <;> simp_all

end CertificateChecks.KernelAP.ParFoldL

namespace CFSG.KC.SlpM

public theorem chk_land (c : Nat) : Nat.land c 1 = c % 2 := by
  change c &&& 1 = _
  rw [Nat.and_one_is_mod]

end CFSG.KC.SlpM

namespace CFSG.Certificates.Kernel.RouteCK

public theorem xor_lt64 {x y : Nat} (hx : x < 64) (hy : y < 64) : x ^^^ y < 64 :=
  Nat.xor_lt_two_pow (n := 6) hx hy

end CFSG.Certificates.Kernel.RouteCK

namespace CFSG.KC.CoPair

public theorem blt_land_shiftLeft (v i : Nat) : Nat.blt 0 (Nat.land v (Nat.shiftLeft 1 i)) = v.testBit i := by
  have h : v &&& 1 <<< i = if v.testBit i then 2 ^ i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow]
    split
    · rename_i hv
      rw [Nat.testBit_two_pow]
      by_cases hij : i = j
      · subst hij
        simp [hv]
      · simp [hij]
    · rename_i hv
      rw [Nat.zero_testBit]
      by_cases hij : i = j
      · subst hij
        simp [hv]
      · simp [hij]
  change Nat.blt 0 (v &&& 1 <<< i) = _
  rw [h]
  split
  · rename_i hv
    rw [hv]
    exact Nat.blt_eq.mpr (Nat.two_pow_pos i)
  · rename_i hv
    simp only [Bool.not_eq_true] at hv
    rw [hv]
    rfl

end CFSG.KC.CoPair
