module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Computability.Reduce
public import Mathlib.Data.LawfulXor.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring.RingNF
public import Init.Core
public import Init.Data.BEq
public import Init.Data.Bool
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.Data.Nat.Fold
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Package
public import Init.Data.Order.Lemmas
public import Init.Data.Zero
public import Init.GrindInstances.Ring.Nat
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Data.Bool.Basic`

Lemmas about notions from `Mathlib.Data.Bool.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem allOnes_bit {X c : Nat} (hc : c < X) : (Nat.sub (Nat.shiftLeft 1 X) 1).testBit c = true := by
  have e : Nat.sub (Nat.shiftLeft 1 X) 1 = 2 ^ X - 1 := by
    rw [← Nat.one_shiftLeft]
    rfl
  rw [e, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hc

theorem allRec {P : ℕ → Bool} : ∀ {n : ℕ},
    Nat.rec (motive := fun _ => Bool) true (fun e ih => Bool.rec (motive := fun _ => Bool) false ih (P e)) n =
      true → ∀ e < n, P e = true
  | 0, _, e, he => absurd he (Nat.not_lt_zero _)
  | n + 1, h, e, he => by
    have h' : Bool.rec (motive := fun _ => Bool) false (Nat.rec (motive := fun _ => Bool) true
        (fun e ih => Bool.rec (motive := fun _ => Bool) false ih (P e)) n) (P n) = true := h
    cases hp : P n
    · rw [hp] at h'
      exact absurd h' Bool.false_ne_true
    · rw [hp] at h'
      rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
      · exact allRec h' e he
      · exact hp

theorem allRec_iff (f : ℕ → Bool) : ∀ n,
    Nat.rec (motive := fun _ => Bool) true (fun q acc => Bool.rec (motive := fun _ => Bool) false acc (f q)) n = true ↔
      ∀ q < n, f q = true
  | 0 => ⟨fun _ q hq => absurd hq (Nat.not_lt_zero q), fun _ => rfl⟩
  | n + 1 => by
    change Bool.rec (motive := fun _ => Bool) false _ (f n) = true ↔ _
    rw [show ∀ a b : Bool, Bool.rec (motive := fun _ => Bool) false b a = (a && b) from
      fun a b => by cases a <;> rfl, Bool.and_eq_true, allRec_iff f n]
    constructor
    · rintro ⟨h2, h1⟩ q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h | rfl
      · exact h1 q h
      · exact h2
    · intro h
      exact ⟨h n (by omega), fun q hq => h q (by omega)⟩

theorem and_one_bit (v k : ℕ) : v >>> k &&& 1 = if v.testBit k then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ k) with h | h <;> simp [h]

theorem bIf_true_iff (c t : Bool) : Bool.rec (motive := fun _ => Bool) true t c = true ↔
    (c = true → t = true) := by
  cases c <;> simp

theorem beq_bit (v b : Nat) : Nat.beq (Nat.land (Nat.shiftRight v b) 1) 1 = v.testBit b := by
  rw [Nat.land_eq, Nat.shiftRight_eq', Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ b) with h | h <;> simp [h]; rfl

theorem beq_dec (a b : ℕ) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

theorem beq_false_iff (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [Bool.eq_false_iff, Ne, Ne, Nat.beq_eq]

theorem beq_mod_two (x : ℕ) : Nat.beq (x % 2) 1 = x.testBit 0 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> rfl

theorem beq_nat {a b : ℕ} (h : (a == b) = true) : a = b := beq_iff_eq.mp h

theorem beq_ne {k : ℕ} (hk : k ≠ 0) : Nat.beq k 0 = false := by
  cases h : Nat.beq k 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h) hk

theorem beq_of_nbeq {a b : ℕ} (h : Nat.beq a b = true) : (a == b) = true :=
  beq_iff_eq.2 (Nat.eq_of_beq_eq_true h)

theorem beq_rec01 (b : Bool) : Nat.beq (Bool.rec (motive := fun _ => ℕ) 0 1 b) 1 = b := by
  cases b <;> rfl

theorem ble_true {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.mpr h

theorem blt_f {a b : ℕ} (h : b ≤ a) : Nat.blt a b = false := by
  rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]
  omega

theorem brec_beq (x y u v : ℕ) :
    (Bool.rec (motive := fun _ => ℕ) u v (Nat.beq x y) : ℕ) = if x = y then v else u := by
  by_cases h : x = y
  · have hb : Nat.beq x y = true := by rw [Nat.beq_eq]; exact h
    rw [hb, ite_eq_left h]
  · have hb : Nat.beq x y = false := Bool.eq_false_iff.2 fun e => h (by rw [Nat.beq_eq] at e; exact e)
    rw [hb, ite_eq_right h]

theorem brec_f (a b : ℕ) : Bool.rec (motive := fun _ => ℕ) a b false = a := rfl

theorem brec_t (a b : ℕ) : Bool.rec (motive := fun _ => ℕ) a b true = b := rfl

theorem chain_at {Q : Nat → Bool} {nG R : Nat}
    (h : ∀ g < nG, ∀ r < R, Q (Nat.add (Nat.mul g R) r) = true) {t : Nat} (ht : t < nG * R) :
    Q t = true := by
  have hR : 0 < R := Nat.pos_of_ne_zero fun e => by simp [e] at ht
  have e : Nat.add (Nat.mul (t / R) R) (t % R) = t := Nat.div_add_mod' t R
  rw [← e]
  exact h _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) _ (Nat.mod_lt _ hR)

theorem dec_ne (i : ℕ) : decide (i ≠ 0) = !Nat.beq i 0 := by
  cases h : Nat.beq i 0
  · have := Nat.ne_of_beq_eq_false h
    simp [this]
  · have := Nat.eq_of_beq_eq_true h
    simp [this]

theorem eq_of_toNatB {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

theorem fld_bit (z k : ℕ) : Nat.land (Nat.shiftRight z k) 1 = (z.testBit k).toNat := by
  change (z >>> k) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]

theorem fld_one_eq (z x : Nat) :
    Nat.land (Nat.shiftRight z x) (nat_lit 1) = if z.testBit x then 1 else 0 := by
  change (z >>> x) &&& 1 = _
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (z / 2 ^ x) with h | h <;> simp [h]

theorem fld_one_eq_zero {M t : ℕ} (h : Nat.land (Nat.shiftRight M t) 1 = 0) :
    M.testBit t = false := by
  have h' : M >>> t &&& 1 = 0 := h
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] at h'
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp [h']

theorem hi_testBit (X p : ℕ) : (Nat.shiftRight X 609961).testBit p = X.testBit (609961 + p) := by
  change (X >>> 609961).testBit p = _
  rw [Nat.testBit_shiftRight]

theorem ite_testBit (q : Prop) [Decidable q] (x j : ℕ) :
    (if q then x else 0).testBit j = (decide q && x.testBit j) := by
  split_ifs with h <;> simp [h]

theorem ite_xor_bool (p q : Bool) (a : ℕ) :
    (if (p ^^ q) = true then a else 0) = (if p = true then a else 0) ^^^ (if q = true then a else 0) := by
  cases p <;> cases q <;> simp

theorem land_pow_eq_zero {s x : ℕ} (h : Nat.land s (Nat.shiftLeft 1 x) = 0) :
    s.testBit x = false := by
  have e : s &&& 2 ^ x = 0 := by rw [← Nat.one_shiftLeft]; exact h
  have := congrArg (fun t => t.testBit x) e
  simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
  exact this

theorem mem_orRec (f : Nat → Nat) (x : Nat) : ∀ len : Nat,
    (Nat.rec (motive := fun _ => Nat) 0 (fun t acc => Nat.lor acc (Nat.shiftLeft 1 (f t))) len :
      Nat).testBit x = true ↔ ∃ t < len, f t = x
  | 0 => by simp
  | len + 1 => by
    change (Nat.lor (Nat.rec (motive := fun _ => Nat) 0
      (fun t acc => Nat.lor acc (Nat.shiftLeft 1 (f t))) len) (Nat.shiftLeft 1 (f len))).testBit x
        = true ↔ _
    rw [show ∀ a b : Nat, Nat.lor a b = a ||| b from fun _ _ => rfl, Nat.testBit_or,
      Bool.or_eq_true, mem_orRec f x len, show ∀ a : Nat, Nat.shiftLeft 1 a = 1 <<< a from
        fun _ => rfl, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨t, ht, e⟩ | e)
      · exact ⟨t, by omega, e⟩
      · exact ⟨len, by omega, e⟩
    · rintro ⟨t, ht, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | h
      · exact Or.inl ⟨t, h, e⟩
      · subst h
        exact Or.inr e

theorem nIf_ble (m y : Nat) : Bool.rec (motive := fun _ => Nat) y m (Nat.ble m y) = min m y := by
  by_cases hle : m ≤ y
  · rw [Nat.ble_eq_true_of_le hle, min_eq_left hle]
  · have h : Nat.ble m y = false := by
      cases h' : Nat.ble m y
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true h') hle
    rw [h, min_eq_right (by omega)]

theorem nat_all_of {n : ℕ} {f : (i : ℕ) → i < n → Bool} (h : ∀ i (hi : i < n), f i hi = true) :
    Nat.all n f = true := by
  rw [Nat.all_eq_finRange_all, List.all_eq_true]
  rintro ⟨i, hi⟩ -
  exact h i hi

theorem nat_any_iff' {n : ℕ} {p : ℕ → Bool} :
    (Nat.any n fun i _ => p i) = true ↔ ∃ i < n, p i = true := by
  rw [Nat.any_eq_finRange_any, List.any_eq_true]
  constructor
  · rintro ⟨⟨i, hi⟩, -, h⟩
    exact ⟨i, hi, h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, List.mem_finRange _, h⟩

theorem nbeqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact h

theorem nbeq_false {a b : ℕ} : Nat.beq a b = false ↔ ¬a = b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem ne_of_not_beq {a b : ℕ} (h : (!Nat.beq a b) = true) : a ≠ b := by
  intro e
  subst e
  simp [Nat.beq_refl] at h

theorem notBeq_of_ne {a b : ℕ} (h : a ≠ b) : (!Nat.beq a b) = true := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem nrec_eq (a b : ℕ) (c : Bool) :
    Bool.rec (motive := fun _ => ℕ) a b c = if c = true then b else a := by
  cases c <;> rfl

theorem orRec_bit (P : ℕ → ℕ) (v : ℕ) : ∀ m,
    (Nat.rec (motive := fun _ => ℕ) 0 (fun i ih => Nat.lor ih (P i)) m : ℕ).testBit v = true ↔
      ∃ i < m, (P i).testBit v = true
  | 0 => by simp
  | m + 1 => by
    change (_ ||| P m).testBit v = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, orRec_bit P v m]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨m, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inl ⟨i, hi, h⟩
      · exact Or.inr h

theorem pow_testBit (i j : ℕ) : (1 <<< i).testBit j = decide (j = i) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h]

theorem recAll_iff (f : ℕ → Bool) (n : ℕ) :
    Nat.rec (motive := fun _ => Bool) true (fun k ih => Bool.and ih (f k)) n = true ↔
      ∀ k < n, f k = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (Nat.rec (motive := fun _ => Bool) true (fun k ih => Bool.and ih (f k)) n && f n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h1 k hk
      · exact h2
    · intro h; exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

theorem recAll_intro {f : ℕ → Bool} : ∀ n, (∀ a < n, f a = true) →
    Nat.rec (motive := fun _ => Bool) true
      (fun a ih => Bool.rec (motive := fun _ => Bool) false ih (f a)) n = true
  | 0, _ => rfl
  | n + 1, h => by
    have h1 := h n (by omega)
    have h2 := recAll_intro n fun a ha => h a (by omega)
    change Bool.rec (motive := fun _ => Bool) false _ (f n) = true
    rw [h1]
    exact h2

theorem s7hi {b j : ℕ} (hj : b.log2 < j) : b.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by norm_num) hj))

theorem slices {F : Nat → Bool} {m : Nat} (h : ∀ s < m, ∀ t < 256, F (Nat.add (256 * s) t) = true) :
    ∀ b < 256 * m, F b = true := by
  intro b hb
  have e : Nat.add (256 * (b / 256)) (b % 256) = b := Nat.div_add_mod b 256
  rw [← e]
  exact h (b / 256) (by omega) (b % 256) (Nat.mod_lt _ (by norm_num))

theorem tbUT_one (n : ℕ) : Nat.testBit 1 n = decide (0 = n) := Nat.testBit_two_pow (n := 0) (m := n)

theorem tb_xor (a b : ℕ) : (a ^^^ b).testBit 0 = (a.testBit 0 ^^ b.testBit 0) :=
  Nat.testBit_xor a b 0

theorem testBit_1 (j : ℕ) : (1 : ℕ).testBit j = decide (j < 1) := Nat.testBit_two_pow_sub_one 1 j

theorem testBit_255 (i : ℕ) : (255 : ℕ).testBit i = decide (i < 8) := by
  rw [show (255 : ℕ) = 2 ^ 8 - 1 by norm_num, Nat.testBit_two_pow_sub_one]

theorem testBit_63 (k : ℕ) : (63 : ℕ).testBit k = decide (k < 6) := by
  have := Nat.testBit_two_pow_sub_one 6 k
  simpa using this

theorem testBit_add_disj {a b : Nat} (h : ∀ p, ¬(a.testBit p = true ∧ b.testBit p = true))
    (p : Nat) : (a + b).testBit p = (a.testBit p || b.testBit p) := by
  have h0 : a &&& b = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    have := h i
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  have hab : a + b < 2 ^ (a + b) := Nat.lt_two_pow_self
  have ha : a < 2 ^ (a + b) := lt_of_le_of_lt (by omega) hab
  have hb : b < 2 ^ (a + b) := lt_of_le_of_lt (by omega) hab
  have hv : BitVec.ofNat (a + b) a &&& BitVec.ofNat (a + b) b = 0#(a + b) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb, h0, BitVec.toNat_zero]
  have key := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ hv)
  rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab] at key
  rw [key, Nat.testBit_or]

theorem testBit_and_one_mul (v r j : Nat) :
    ((v &&& 1) * r).testBit j = (v.testBit 0 && r.testBit j) := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]

theorem testBit_byte {y b : ℕ} (hy : y < 256) (hb : 8 ≤ b) : y.testBit b = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (by
    calc 256 = 2 ^ 8 := rfl
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb))

theorem testBit_eq_beq (x j : Nat) : x.testBit j = Nat.beq (Nat.land (Nat.shiftRight x j) 1) 1 := by
  have h : Nat.land (Nat.shiftRight x j) 1 = (x >>> j) % 2 := Nat.and_one_is_mod _
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one (x >>> j) with h2 | h2 <;>
    simp [h2, Nat.testBit, Nat.one_and_eq_mod_two]; rfl

theorem testBit_ite (c : Bool) (n j : ℕ) :
    (if c = true then n else 0).testBit j = (c && n.testBit j) := by
  cases c <;> simp

theorem testBit_lt_4096 {x j : ℕ} (hx : x < 4096) (hj : 12 ≤ j) : x.testBit j = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx
    (by calc (4096 : ℕ) = 2 ^ 12 := rfl
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj))

theorem testBit_lt_64 {v b : Nat} (hv : v < 64) (hb : 6 ≤ b) : v.testBit b = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hb :
    2 ^ 6 ≤ 2 ^ b))

theorem testBit_mod (x i : ℕ) : (x % 64).testBit i = (decide (i < 6) && x.testBit i) :=
  Nat.testBit_mod_two_pow x 6 i

theorem testBit_mod32 (p : ℕ) {b : ℕ} (hb : b < 5) : p.testBit b = (p % 32).testBit b := by
  rw [(by rfl : (32 : ℕ) = 2 ^ 5), Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]

theorem testBit_of_land {BM p : ℕ} (h : 0 < Nat.land BM (Nat.shiftLeft 1 p)) : BM.testBit p = true := by
  by_contra hb
  simp only [Bool.not_eq_true] at hb
  have e : Nat.land BM (Nat.shiftLeft 1 p) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    change (BM &&& 1 <<< p).testBit j = _
    rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : p = j
    · subst hj
      simp [hb]
    · simp [hj]
  omega

theorem testBit_one' (i : ℕ) : Nat.testBit 1 i = decide (i = 0) := by
  rw [← pow_zero 2, Nat.testBit_two_pow]
  simp only [eq_comm]

theorem testBit_one_iff (a : ℕ) : (1 : ℕ).testBit a = true ↔ a = 0 := by
  rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
  simp [eq_comm]

theorem testBit_or_pow (m x c : ℕ) :
    (m ||| 1 <<< x).testBit c = (m.testBit c || decide (c = x)) := by
  rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
  simp [eq_comm]

theorem testBit_pack_step {c r : ℕ} (hc : c < 64) (k : ℕ) :
    (c + 64 * r).testBit k = if k < 6 then c.testBit k else r.testBit (k - 6) := by
  rw [show c + 64 * r = 2 ^ 6 * r + c by ring]
  exact Nat.testBit_two_pow_mul_add r (by simpa using hc) k

theorem testBit_pos {r j : ℕ} (hj : j < 32) (k : ℕ) :
    (32 * r + j).testBit (k + 5) = r.testBit k := by
  have := Nat.testBit_two_pow_mul_add r (i := 5) (b := j) (by simpa using hj) (k + 5)
  simp only [Nat.reducePow] at this
  rw [this, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem testBit_set (S k j : ℕ) :
    (Nat.lor S (Nat.shiftLeft 1 k)).testBit j = true ↔ S.testBit j = true ∨ j = k := by
  rw [show Nat.lor S (Nat.shiftLeft 1 k) = S ||| 1 <<< k from rfl, Nat.testBit_lor,
    Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_iff]
  exact or_congr Iff.rfl eq_comm

theorem testBit_seven (i : ℕ) : Nat.testBit 7 i = decide (i < 3) := by
  rw [show (7 : ℕ) = 2 ^ 3 - 1 from rfl, Nat.testBit_two_pow_sub_one]

theorem testBit_shl1 (k i : ℕ) : (1 <<< k).testBit i = decide (k = i) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem tree_ne {i : ℕ} (hi : 0 < i) : Nat.beq i 0 = false := by
  rcases i with _ | i
  · omega
  · rfl

theorem two_mul_bit0 (m : ℕ) : (2 * m).testBit 0 = false := by
  rw [Nat.testBit_zero]
  simp

theorem xor_toNat (a b : Bool) : Nat.xor a.toNat b.toNat = (a ^^ b).toNat := by
  cases a <;> cases b <;> rfl

section

theorem all_iffK{n : Nat} {f : Nat → Bool} :
    (Nat.all n fun i _ => f i) = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.all_succ, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h1 i h
      · subst h
        exact h2
    · intro h
      exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

theorem and_eq_self_iff {M N : ℕ} :
    M &&& N = M ↔ ∀ j, M.testBit j = true → N.testBit j = true := by
  constructor
  · intro h j hj
    have := congrArg (fun z => z.testBit j) h
    rw [Nat.testBit_land] at this
    simpa [hj] using this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    cases hMj : M.testBit j <;> simp_all

theorem beq_mod_two_false {c : ℕ} (h : c % 2 = 1) : Nat.beq (Nat.mod c 2) 0 = false := by
  cases hb : Nat.beq (Nat.mod c 2) 0 with
  | false => rfl
  | true =>
    have : c % 2 = 0 := Nat.eq_of_beq_eq_true hb
    omega

theorem beq_mod_two_true {c : ℕ} (h : c % 2 = 0) : Nat.beq (Nat.mod c 2) 0 = true := by
  rw [Nat.beq_eq]; exact h

theorem beq_true_nat {a b : ℕ} (h : a = b) : (a == b) = true := by simp [h]

theorem bitShift (s x i k : Nat) :
    Nat.lor s (Nat.shiftLeft (Nat.land (Nat.shiftRight x i) (nat_lit 1)) k) =
      if x.testBit i = true then Nat.lor s (Nat.shiftLeft 1 k) else s := by
  have e : Nat.land (Nat.shiftRight x i) 1 = if x.testBit i = true then 1 else 0 := by
    change (x >>> i) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
  rw [e]
  split
  · rfl
  · change s ||| 0 <<< k = s
    rw [Nat.zero_shiftLeft, Nat.or_zero]

theorem ble_ne {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.2 (by simpa [Nat.ble_eq] using h)

theorem brec_zero {Q : ℕ → Prop} (h0 : Q 0) {Y : ℕ} {c : Bool}
    (h : c = true → Q Y) :
    Q (Bool.rec (motive := fun _ => ℕ) (nat_lit 0) Y c) := by
  cases c
  · exact h0
  · exact h rfl

theorem cent_blt (i k : ℕ) : Nat.blt i k = true ↔ i < k := by
  rw [Nat.blt_eq]

lemma ggK1Dk_decide_and (a b : Prop) [Decidable a] [Decidable b] :
    decide (a ∧ b) = (decide a && decide b) := by
  by_cases ha : a <;> by_cases hb : b <;> simp_all

theorem ite_xor_eq (b : Bool) (acc a : ℕ) :
    (if b then acc ^^^ a else acc) = acc ^^^ (if b then a else 0) := by
  cases b <;> simp

theorem lt_32_ite (b : Bool) {a : ℕ} (h : a < 32) : (if b then a else 0) < 32 := by
  cases b <;> simp [h]

lemma natAny_iff (n : ℕ) (f : (i : ℕ) → i < n → Bool) :
    Nat.any n f = true ↔ ∃ i, ∃ h : i < n, f i h = true := by
  rw [Nat.any_eq_finRange_any, List.any_eq_true]
  constructor
  · rintro ⟨x, -, hx⟩; exact ⟨x.1, x.2, hx⟩
  · rintro ⟨i, hi, hf⟩; exact ⟨⟨i, hi⟩, List.mem_finRange _, hf⟩

theorem not_beq {a b : ℕ} (h : (!Nat.beq a b) = true) : Nat.beq a b = false := by
  simpa using h

theorem plBrecN (b : Bool) (x y : ℕ) :
    Bool.rec (motive := fun _ => ℕ) x y b = if b = true then y else x := by cases b <;> rfl

theorem rec01_eq_iff (b : Bool) : (Bool.rec (motive := fun _ => Nat) 0 1 b = 1) ↔ b = true := by
  cases b <;> simp

theorem rec_xor_false : ∀ n,
    Nat.rec (motive := fun _ => Bool) false (fun _ acc => acc ^^ false) n = false
  | 0 => rfl
  | n + 1 => (congrArg (· ^^ false) (rec_xor_false n)).trans (Bool.xor_false false)

theorem testBit_eq_mod (x i : ℕ) : x.testBit i = decide ((x >>> i) % 2 = 1) := by
  rw [← Nat.testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]

theorem testBit_nIfF (c : Bool) (x y t : ℕ) :
    (Bool.rec (motive := fun _ => ℕ) y x c).testBit t = (if c then x.testBit t else y.testBit t) := by
  cases c <;> rfl

theorem testBit_two_mul_add_one_succ (I j : ℕ) :
    (2 * I + 1).testBit (j + 1) = I.testBit j := by
  change (2 ^ 1 * I + 1).testBit (j + 1) = I.testBit j
  rw [Nat.testBit_two_pow_mul_add I (show (1:ℕ) < 2^1 by norm_num),
    ite_eq_right (by omega : ¬ (j + 1) < 1), Nat.add_sub_cancel_right]

theorem testBit_xorRec (g : Nat → Nat) (i : Nat) : ∀ n,
    (Nat.rec (motive := fun _ => Nat) 0 (fun k acc => acc ^^^ g k) n).testBit i =
      Nat.rec (motive := fun _ => Bool) false (fun k acc => acc ^^ (g k).testBit i) n
  | 0 => Nat.zero_testBit i
  | n + 1 => (Nat.testBit_xor _ _ _).trans (congrArg (· ^^ (g n).testBit i) (testBit_xorRec g i n))

end

end CFSG

end

namespace CFSG.Quasithin.D35Chk

public theorem shiftLeft_lt {x n s N : ℕ} (hx : x < 2 ^ n) (h : n + s ≤ N) :
    Nat.shiftLeft x s < 2 ^ N := by
  rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]
  calc x * 2 ^ s < 2 ^ n * 2 ^ s := Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos s)
    _ = 2 ^ (n + s) := (Nat.pow_add 2 n s).symm
    _ ≤ 2 ^ N := Nat.pow_le_pow_right (by decide) h

end CFSG.Quasithin.D35Chk

namespace CFSG.KC.FzUT

public theorem and63 (x : Nat) : x &&& 63 = x % 64 := by
  have := Nat.and_two_pow_sub_one_eq_mod x 6
  norm_num at this
  exact this

end CFSG.KC.FzUT

namespace CFSG.KC.Misc.Xi

public theorem or_two_pow_of_testBit_true {x p : Nat} (h : x.testBit p = true) : x ||| 2 ^ p = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hi : p = i
  · subst hi
    simp [h]
  · simp [hi]

end CFSG.KC.Misc.Xi

namespace CFSG.KS.PK.T46Pk

public theorem or_two_pow_of_testBit_false {x p : Nat} (h : x.testBit p = false) :
    x ||| 2 ^ p = x + 2 ^ p := by
  obtain ⟨q, r, hrlt, rfl⟩ : ∃ q r, r < 2 ^ (p + 1) ∧ x = 2 ^ (p + 1) * q + r :=
    ⟨x / 2 ^ (p + 1), x % 2 ^ (p + 1), Nat.mod_lt _ (Nat.two_pow_pos _),
      (Nat.div_add_mod _ _).symm⟩
  rw [Nat.testBit_two_pow_mul_add q hrlt p, ite_eq_left (Nat.lt_succ_self p)] at h
  have hr : r < 2 ^ p := by
    rcases Nat.lt_or_ge r (2 ^ p) with hlt | hge
    · exact hlt
    · exact absurd (Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hge hrlt)
        (by rw [h]; decide)
  have hlt1 : r + 2 ^ p < 2 ^ (p + 1) := by
    rw [Nat.pow_succ]
    omega
  calc (2 ^ (p + 1) * q + r) ||| 2 ^ p
      = ((2 ^ (p + 1) * q) ||| r) ||| 2 ^ p := by rw [← Nat.two_pow_add_eq_or_of_lt hrlt]
    _ = (2 ^ (p + 1) * q) ||| (r ||| 2 ^ p) := Nat.or_assoc _ _ _
    _ = (2 ^ (p + 1) * q) ||| (r + 2 ^ p) := by rw [Nat.or_two_pow_eq_add_of_lt hr]
    _ = 2 ^ (p + 1) * q + (r + 2 ^ p) := (Nat.two_pow_add_eq_or_of_lt hlt1 q).symm
    _ = (2 ^ (p + 1) * q + r) + 2 ^ p := by omega

end CFSG.KS.PK.T46Pk

namespace CFSG.KC.O8

public theorem _root_.CFSG.KC.O8.card_filter_range' (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter p).card = ((List.range n).filter fun i => decide (p i)).length := by
  rw [Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card]

end CFSG.KC.O8

namespace CFSG.LargeExtraspecial.O62.Code

public theorem testBit_step_lt {c r : ℕ} (hc : c < 64) {k : ℕ} (hk : k < 6) :
    (c + 64 * r).testBit k = c.testBit k := by
  rw [testBit_pack_step hc, ite_eq_left hk]

end CFSG.LargeExtraspecial.O62.Code

namespace CFSG.KC.D4Q2K

end CFSG.KC.D4Q2K

namespace CFSG.KC.Fi24Oct

public theorem shl_one (n : Nat) : Nat.shiftLeft 1 n = 2 ^ n := Nat.one_shiftLeft n

end CFSG.KC.Fi24Oct
