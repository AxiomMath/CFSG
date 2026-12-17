module
public import Init.Core
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas


/-!
# Supplementary lemmas for `Init.Data.Nat.Bitwise.Basic`

Lemmas about notions from `Init.Data.Nat.Bitwise.Basic` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem and255_lt (x : Nat) : x &&& 255 < 256 :=
  Nat.and_lt_two_pow (n := 8) x (by decide)

theorem and_three_lt (n : Nat) : n &&& 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right

theorem applyCols_aux_cancel (u v r : Nat) : (u ^^^ r) ^^^ (v ^^^ r) = u ^^^ v := by
  rw [Nat.xor_assoc, Nat.xor_comm r (v ^^^ r), Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem bit_of {n c : Nat} (h : Nat.beq (Nat.land (Nat.shiftRight n c) 1) 1 = true) :
    n.testBit c = true := by
  have h1 : (n >>> c) % 2 = 1 := by
    rw [← Nat.and_one_is_mod]
    exact Nat.eq_of_beq_eq_true h
  rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, h1]
  rfl

theorem bit_of_fld1 {m p : Nat} (h : Nat.land (Nat.shiftRight m p) 1 = 1) :
    m.testBit p = true := by
  rw [Nat.shiftRight_eq', Nat.land_eq, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at h
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  exact h

theorem c8_xor_cancel {a x y : Nat} (h : a ^^^ x = a ^^^ y) : x = y := by
  have := congrArg (a ^^^ ·) h
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at this
  exact this

theorem chkXlt : ∀ a < 32, ∀ b < 32, a ^^^ b < 32 := by decide +kernel

theorem ck_xlc (a b c : Nat) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← Nat.xor_assoc, Nat.xor_comm a b, Nat.xor_assoc]

theorem full_testBit (N i : Nat) : ((1 <<< N) - 1).testBit i = decide (i < N) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem ite_xor_mod (m m' b : Nat) : (if (m ^^^ m') % 2 = 1 then b else 0) =
    (if m % 2 = 1 then b else 0) ^^^ (if m' % 2 = 1 then b else 0) := by
  have h' : decide ((m ^^^ m') % 2 = 1) = (decide (m % 2 = 1) ^^ decide (m' % 2 = 1)) := by
    rw [← Nat.testBit_zero, ← Nat.testBit_zero, ← Nat.testBit_zero, Nat.testBit_xor]
  by_cases ha : m % 2 = 1 <;> by_cases hb : m' % 2 = 1
  · rw [decide_eq_true ha, decide_eq_true hb] at h'
    rw [ite_eq_right (of_decide_eq_false h'), ite_eq_left ha, ite_eq_left hb, Nat.xor_self]
  · rw [decide_eq_true ha, decide_eq_false hb] at h'
    rw [ite_eq_left (of_decide_eq_true h'), ite_eq_left ha, ite_eq_right hb, Nat.xor_zero]
  · rw [decide_eq_false ha, decide_eq_true hb] at h'
    rw [ite_eq_left (of_decide_eq_true h'), ite_eq_right ha, ite_eq_left hb, Nat.zero_xor]
  · rw [decide_eq_false ha, decide_eq_false hb] at h'
    rw [ite_eq_right (of_decide_eq_false h'), ite_eq_right ha, ite_eq_right hb, Nat.xor_zero]

theorem land63_lt (n : Nat) : Nat.land n 63 < 64 := Nat.lt_succ_of_le Nat.and_le_right

theorem land_63 (n : Nat) : Nat.land n (nat_lit 63) = n % 64 :=
  Nat.and_two_pow_sub_one_eq_mod n 6

theorem lin_zero {F : Nat → Nat} (hF : ∀ a b, F (a ^^^ b) = F a ^^^ F b) : F 0 = 0 := by
  have := hF 0 0
  simp only [Nat.xor_self] at this
  exact this

theorem mr_beq0 : ∀ x < 4, (x == 0) = !(x.testBit 0 || x.testBit 1) := by decide

theorem mr_tb_shl (a n i : Nat) :
    (Nat.shiftLeft a n).testBit i = (decide (n ≤ i) && a.testBit (i - n)) :=
  Nat.testBit_shiftLeft a

theorem r_shl (x k : Nat) : Nat.shiftLeft x k = x <<< k := rfl

theorem raw_land (a b : Nat) : Nat.land a b = a &&& b := rfl

theorem raw_xor (x y : Nat) : Nat.xor x y = x ^^^ y := rfl

theorem shiftLeft_six (x : Nat) : Nat.shiftLeft x (nat_lit 6) = x * 64 := by
  change x <<< 6 = x * 64
  rw [Nat.shiftLeft_eq]

theorem shiftRight_one_eq_six (x : Nat) : Nat.shiftRight x 6 = x / 64 := Nat.shiftRight_eq_div_pow x 6

theorem shiftRight_six (n : Nat) : Nat.shiftRight n (nat_lit 6) = n / 64 :=
  Nat.shiftRight_eq_div_pow n 6

theorem tb_land (a b k : Nat) : (Nat.land a b).testBit k = (a.testBit k && b.testBit k) :=
  Nat.testBit_and a b k

theorem tb_lor (a b k : Nat) : (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) :=
  Nat.testBit_or a b k

theorem tb_shl (x n i : Nat) : (Nat.shiftLeft x n).testBit i = (decide (i ≥ n) && x.testBit (i - n)) :=
  Nat.testBit_shiftLeft x

theorem testBit_cond (e : Bool) (x j : Nat) : (cond e x 0).testBit j = (e && x.testBit j) := by
  cases e <;> simp

theorem testBit_nIf (b : Bool) (X i : Nat) :
    (Bool.rec (motive := fun _ => Nat) 0 X b).testBit i = (b && X.testBit i) := by
  cases b
  · exact Nat.zero_testBit i
  · rfl

theorem testBit_one_shiftLeft (m y : Nat) : (Nat.shiftLeft 1 m).testBit y = decide (m = y) := by
  change (1 <<< m).testBit y = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_onesY (w i : Nat) : (Nat.sub (Nat.shiftLeft 1 w) 1).testBit i = decide (i < w) := by
  change (1 <<< w - 1).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem testBit_or_one_shiftLeft (b x j : Nat) :
    (b ||| (1 <<< x)).testBit j = (b.testBit j || decide (x = j)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem two_mul_bit_succ (d m : Nat) : (2 * d).testBit (m + 1) = d.testBit m := by
  rw [Nat.testBit_add_one]
  congr 1
  omega

theorem xor_eq_of {x y : Nat} (h : Nat.xor x y = 0) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  have e := congrArg (fun n => Nat.testBit n j) h
  change (x ^^^ y).testBit j = (0 : Nat).testBit j at e
  rw [Nat.testBit_xor, Nat.zero_testBit] at e
  revert e
  cases x.testBit j <;> cases y.testBit j <;> decide

theorem xor_le_one {a b : Nat} (ha : a ≤ 1) (hb : b ≤ 1) : a ^^^ b ≤ 1 := by
  have := Nat.xor_lt_two_pow (n := 1) (x := a) (y := b) (by omega) (by omega)
  omega

theorem xor_lt128 {a b : Nat} (ha : a < 128) (hb : b < 128) : a ^^^ b < 128 :=
  Nat.xor_lt_two_pow (n := 7) ha hb

theorem xor_lt32 {m n : Nat} (hm : m < 32) (hn : n < 32) : m ^^^ n < 32 :=
  Nat.xor_lt_two_pow (n := 5) hm hn

theorem xor_lt_256 {a b : Nat} (ha : a < 256) (hb : b < 256) : a ^^^ b < 256 :=
  Nat.xor_lt_two_pow (n := 8) ha hb

theorem xor_lt_sixteen {a b : Nat} (ha : a < 16) (hb : b < 16) : a ^^^ b < 16 :=
  Nat.xor_lt_two_pow (n := 4) ha hb

theorem xor_mod16 (a b : Nat) : (a ^^^ b) % 16 = a % 16 ^^^ b % 16 :=
  Nat.xor_mod_two_pow (n := 4)

theorem xor_right_swap (u v r : Nat) : (u ^^^ r) ^^^ v = (u ^^^ v) ^^^ r := by
  rw [Nat.xor_assoc, Nat.xor_comm r v, ← Nat.xor_assoc]

theorem xor_xor_xor (a b c d : Nat) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  rw [Nat.xor_assoc, ← Nat.xor_assoc b, Nat.xor_comm b c, Nat.xor_assoc, ← Nat.xor_assoc]

section

theorem and_one_beq (y : Nat) : Nat.beq (y &&& 1) 1 = y.testBit 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one y with h | h <;> rw [h] <;> rfl

theorem bit_shl (x m : Nat) : (x % 2) <<< m = if (x % 2 == 1) then 1 <<< m else 0 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h]
  · simp
  · rfl

theorem bit_testBit (v b : Nat) : (Nat.land (Nat.shiftRight v b) 1 = 1) ↔ v.testBit b = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  change (v >>> b &&& 1 = 1) ↔ _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

theorem land_one (st : Nat) : Nat.land st (nat_lit 1) = st % 2 := Nat.and_one_is_mod st

theorem pack_eq {c T D : Nat} (hc : c < 256) (hT : T < 8) (_hD : D < 8) :
    Nat.lor c (Nat.lor (Nat.shiftLeft T 8) (Nat.shiftLeft D 11)) = c + 256 * T + 2048 * D := by
  have e1 : T <<< 8 = T * 256 := Nat.shiftLeft_eq T 8
  have e2 : D <<< 11 = D * 2048 := Nat.shiftLeft_eq D 11
  have h1 : (T <<< 8 ||| c) = T * 256 + c := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega) T, e1]
  have h2 : (D <<< 11 ||| (T * 256 + c)) = D * 2048 + (T * 256 + c) := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega) D, e2]
  change c ||| (T <<< 8 ||| D <<< 11) = _
  rw [Nat.or_comm (T <<< 8), ← Nat.or_assoc, Nat.or_comm c, Nat.or_assoc, Nat.or_comm c, h1, h2]
  omega

theorem ru16_land7 (x : Nat) : Nat.land x 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3

theorem shiftRight_eleven_demp (x : Nat) : Nat.shiftRight x 11 = x / 2048 := Nat.shiftRight_eq_div_pow x 11

theorem testBit_127 (i : Nat) : (127 : Nat).testBit i = decide (i < 7) :=
  Nat.testBit_two_pow_sub_one 7 i

theorem testBit_ite01 (b : Bool) (i : Nat) :
    (if b = true then 1 else 0 : Nat).testBit i = (b && decide (i = 0)) := by
  cases b
  · simp
  · simp only [↓reduceIte]
    rw [← Nat.pow_zero 2, Nat.testBit_two_pow]
    simp [eq_comm]

end

end CFSG

end

namespace Certificates.KernelTower

public theorem _root_.CFSG.KC.FzZ8.land63 (a : Nat) : Nat.land a 63 = a % 64 := Nat.and_two_pow_sub_one_eq_mod a 6

end Certificates.KernelTower

namespace CertificateChecks.KernelCo2Smith

public theorem tb_shr (x n i : Nat) : (Nat.shiftRight x n).testBit i = x.testBit (n + i) :=
  Nat.testBit_shiftRight x

end CertificateChecks.KernelCo2Smith
