module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Tactic.LinearCombination
public import Init.BinderNameHint
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Nat.Mod
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.PropLemmas
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.SpecificGroups.Quaternion`

Lemmas about notions from `Mathlib.GroupTheory.SpecificGroups.Quaternion` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem Q8_gen : ∀ u : QuaternionGroup 2, ∃ m < 4, ∃ n < 2,
    u = (QuaternionGroup.a 1) ^ m * (QuaternionGroup.xa 0) ^ n := by decide +kernel

open QuaternionGroup in
theorem a_n_mul_self {n : ℕ} : (a (n : ZMod (2 * n)) : QuaternionGroup n) *
    a (n : ZMod (2 * n)) = 1 := by
  rw [a_mul_a, ← Nat.cast_add, show n + n = 2 * n by ring, ZMod.natCast_self, a_zero]

open QuaternionGroup in
theorem a_pow_nat {n : ℕ} (i : ZMod (2 * n)) (k : ℕ) :
    (a i : QuaternionGroup n) ^ k = a ((k : ZMod (2 * n)) * i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, a_mul_a]
    congr 1
    push_cast
    ring

theorem card_of_quat {G : Type*} [Group G] {A : Subgroup G}
    (hA : Nonempty (↥A ≃* QuaternionGroup 2)) : Nat.card A = 8 := by
  obtain ⟨e⟩ := hA
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]

theorem card_quat {r : ℕ} (hr : 2 ≤ r) : Nat.card (QuaternionGroup (2 ^ (r - 2))) = 2 ^ r := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rw [Nat.add_sub_cancel, pow_add]
  ring

theorem card_quaternionGroup_two_pow (N : ℕ) : Nat.card (QuaternionGroup (2 ^ N)) = 4 * 2 ^ N := by
  have : NeZero (2 ^ N) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

theorem card_quaternion_two : Nat.card (QuaternionGroup 2) = 8 := by
  rw [Nat.card_eq_fintype_card, QuaternionGroup.card]

theorem card_sq_ne_one_quaternion : (Finset.univ.filter fun x : QuaternionGroup 2 => x * x ≠ 1).card = 6 := by
  decide

theorem card_sq_one_quaternion :
    Nat.card {q : QuaternionGroup 2 // q * q = 1} = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem centralHalf_sq (q : ℕ) :
    QuaternionGroup.a (q : ZMod (2 * q)) ^ 2 = 1 := by
  rw [pow_two, QuaternionGroup.a_mul_a, ← QuaternionGroup.a_zero]
  congr 1
  rw [← two_mul]
  exact_mod_cast ZMod.natCast_self (2 * q)

theorem isSolvable_quat : Group.IsSolvable (QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (QuaternionGroup 2) := by
    refine IsPGroup.of_card (n := 3) ?_
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    norm_num
  have := hp.isNilpotent
  infer_instance

theorem orderOf_quat_a_two : orderOf (QuaternionGroup.a 2 : QuaternionGroup 2) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide) (by decide)

open QuaternionGroup in
theorem q8_a2_sq : (a 2 : QuaternionGroup 2) * a 2 = 1 := by decide

open QuaternionGroup in
theorem q8_a_one_sq : (a 1 : QuaternionGroup 2) * a 1 = a 2 := by decide

theorem q8_a_two_comm : ∀ q : QuaternionGroup 2, q * QuaternionGroup.a 2 = QuaternionGroup.a 2 * q := by
  decide

theorem q8_cases : ∀ q : QuaternionGroup 2,
    q = 1 ∨ q = QuaternionGroup.a 2 ∨ q * q = QuaternionGroup.a 2 := by decide

theorem q8_center : ∀ g : QuaternionGroup 2, (∀ h, h * g = g * h) → g = 1 ∨ g = .a 2 := by
  decide

theorem q8_center_sq : ∀ p : QuaternionGroup 2, (∀ q, p * q = q * p) → p * p = 1 := by
  decide +kernel

theorem q8_comm : ∀ x y : QuaternionGroup 2,
    x * y * x⁻¹ * y⁻¹ = 1 ∨ x * y * x⁻¹ * y⁻¹ = QuaternionGroup.a 2 := by decide

theorem q8_gen : ∀ γ : QuaternionGroup 2, ∃ i : Fin 4, ∃ j : Fin 2,
    γ = QuaternionGroup.a 1 ^ i.val * QuaternionGroup.xa 0 ^ j.val := by decide

open QuaternionGroup in
theorem q8_ne : (a 2 : QuaternionGroup 2) ≠ 1 := by decide

theorem q8_nonabelian : ∃ x y : QuaternionGroup 2, x * y ≠ y * x := by decide

theorem q8_noncomm : (QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0 ≠
    QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide

theorem q8_order_a : orderOf (QuaternionGroup.a 1 : QuaternionGroup 2) = 4 := by
  rw [QuaternionGroup.orderOf_a_one]

theorem q8_sq : ∀ x : QuaternionGroup 2, x ^ 2 = 1 ∨ x ^ 2 = QuaternionGroup.a 2 := by decide

open QuaternionGroup in
theorem q8_xa_zero_sq : (xa 0 : QuaternionGroup 2) * xa 0 = a 2 := by decide

theorem qEight_conj : ∀ g h : QuaternionGroup 2, g ^ 2 ≠ 1 → h ^ 2 ≠ 1 → h ≠ g → h ≠ g⁻¹ →
    h * g * h⁻¹ = g⁻¹ := by decide

open QuaternionGroup in
theorem qEight_generators :
    (a 1 : QuaternionGroup 2) ^ 2 ≠ 1 ∧ (xa 0 : QuaternionGroup 2) ^ 2 ≠ 1 ∧
      (a 1 * xa 0 : QuaternionGroup 2) ^ 2 ≠ 1 ∧
      (xa 0 : QuaternionGroup 2) ≠ a 1 ∧ (xa 0 : QuaternionGroup 2) ≠ (a 1)⁻¹ ∧
      (a 1 * xa 0 : QuaternionGroup 2) ≠ a 1 ∧ (a 1 * xa 0 : QuaternionGroup 2) ≠ (a 1)⁻¹ ∧
      (a 1 * xa 0 : QuaternionGroup 2) ≠ xa 0 ∧ (a 1 * xa 0 : QuaternionGroup 2) ≠ (xa 0)⁻¹ := by
  decide

open QuaternionGroup in
theorem qg_mem_a_or_xa {N : ℕ} (g : QuaternionGroup N) : (∃ i, g = a i) ∨ ∃ i, g = xa i := by
  cases g with
  | a i => exact Or.inl ⟨i, rfl⟩
  | xa i => exact Or.inr ⟨i, rfl⟩

theorem quat_a_one_xa_zero_not_comm {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (QuaternionGroup.a 1 : QuaternionGroup n) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by
  intro h
  rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] at h
  have h1 : (0 : ZMod (2 * n)) - 1 = 0 + 1 := QuaternionGroup.xa.inj h
  have h2 : ((2 : ℕ) : ZMod (2 * n)) = 0 := by
    push_cast
    linear_combination -h1
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem quat_closure :
    Subgroup.closure ({QuaternionGroup.a 1, QuaternionGroup.xa 0} :
      Set (QuaternionGroup 2)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hA : ∀ k : ℕ, (QuaternionGroup.a (k : ZMod (2 * 2)) : QuaternionGroup 2) ∈
      Subgroup.closure ({QuaternionGroup.a 1, QuaternionGroup.xa 0} :
        Set (QuaternionGroup 2)) := by
    intro k
    rw [← QuaternionGroup.a_one_pow]
    exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) k
  have hX : (QuaternionGroup.xa 0 : QuaternionGroup 2) ∈
      Subgroup.closure ({QuaternionGroup.a 1, QuaternionGroup.xa 0} :
        Set (QuaternionGroup 2)) :=
    Subgroup.subset_closure (by simp)
  cases x with
  | a i => simpa using hA i.val
  | xa i =>
    have h1 := Subgroup.mul_mem _ hX (hA i.val)
    rw [QuaternionGroup.xa_mul_a] at h1
    simpa using h1

theorem quat_inv_a (parameter : ℕ) (residue : ZMod (2 * parameter)) :
    (QuaternionGroup.a residue)⁻¹ = QuaternionGroup.a (-residue) := by
  apply inv_eq_of_mul_eq_one_right
  rw [QuaternionGroup.a_mul_a, add_neg_cancel]
  rfl

theorem quat_inv_xa (parameter : ℕ) (residue : ZMod (2 * parameter)) :
    (QuaternionGroup.xa residue)⁻¹ = QuaternionGroup.xa ((parameter : ZMod (2 * parameter)) + residue) := by
  apply inv_eq_of_mul_eq_one_right
  rw [QuaternionGroup.xa_mul_xa]
  have hzero : (parameter : ZMod (2 * parameter)) + (parameter : ZMod (2 * parameter)) = 0 := by
    rw [← Nat.cast_add]
    convert ZMod.natCast_self (2 * parameter) using 1
    congr 1
    omega
  have heq : (parameter : ZMod (2 * parameter)) +
      ((parameter : ZMod (2 * parameter)) + residue) - residue = 0 := by
    rw [← add_assoc, hzero, zero_add, sub_self]
  rw [heq]
  rfl

open QuaternionGroup in
theorem quat_invol {m : ℕ} [NeZero m] (x : QuaternionGroup m) (hx : x * x = 1) :
    x = 1 ∨ x = QuaternionGroup.a (m : ZMod (2 * m)) := by
  cases x with
  | a i =>
    rw [a_mul_a, one_def] at hx
    have h1 : i + i = 0 := by injection hx
    have h2 : (2 * i.val : ℕ) ≡ 0 [MOD 2 * m] := by
      have : ((2 * i.val : ℕ) : ZMod (2 * m)) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        have : (2 : ZMod (2 * m)) * i = i + i := by ring
        rw [this, h1]
      exact Nat.modEq_zero_iff_dvd.2 ((ZMod.natCast_eq_zero_iff _ _).1 this)
    have hdvd : m ∣ i.val :=
      Nat.dvd_of_mul_dvd_mul_left (by norm_num) (Nat.modEq_zero_iff_dvd.1 h2)
    have hlt : i.val < 2 * m := ZMod.val_lt i
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : k < 2 := by
      by_contra hk2
      push Not at hk2
      have : m * 2 ≤ m * k := Nat.mul_le_mul_left m hk2
      have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      omega
    interval_cases k
    · left
      have h0 : i.val = 0 := by simpa using hk
      have : i = 0 := (ZMod.val_eq_zero i).1 h0
      rw [this, one_def]
    · right
      have hv : i.val = m := by simpa using hk
      have : i = (m : ZMod (2 * m)) :=
        calc i = (i.val : ZMod (2 * m)) := (ZMod.natCast_zmod_val i).symm
          _ = (m : ZMod (2 * m)) := by rw [hv]
      rw [this]
  | xa i =>
    exfalso
    rw [xa_mul_xa, one_def] at hx
    have h2 : ((m : ZMod (2 * m)) + i - i) = 0 := by injection hx
    have h3 : (m : ZMod (2 * m)) = 0 := by rwa [add_sub_cancel_right] at h2
    have h4 := (ZMod.natCast_eq_zero_iff m (2 * m)).1 h3
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have := Nat.le_of_dvd hm h4
    omega

theorem quat_invol_unique {n : ℕ} [NeZero n] {w : QuaternionGroup n} (hw : w * w = 1)
    (hw1 : w ≠ 1) : w = QuaternionGroup.a (n : ZMod (2 * n)) := by
  cases w with
  | a i =>
    rw [QuaternionGroup.a_mul_a, QuaternionGroup.one_def] at hw
    have hii : i + i = 0 := QuaternionGroup.a.inj hw
    have hi0 : i ≠ 0 := fun h0 => hw1 (by rw [h0, QuaternionGroup.one_def])
    have hpos : 0 < 2 * n := Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne n))
    have : NeZero (2 * n) := ⟨hpos.ne'⟩
    have hval := congrArg ZMod.val hii
    rw [ZMod.val_add, ZMod.val_zero] at hval
    have hlt : i.val < 2 * n := ZMod.val_lt i
    have hv0 : i.val ≠ 0 := fun h0 => hi0 ((ZMod.val_eq_zero i).mp h0)
    have hvn : i.val = n := by
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hval
      rcases k with _ | _ | k
      · omega
      · omega
      · nlinarith
    congr 1
    apply ZMod.val_injective
    rw [hvn, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  | xa i =>
    exfalso
    rw [QuaternionGroup.xa_mul_xa, add_sub_cancel_right, QuaternionGroup.one_def] at hw
    have hn : ((n : ℕ) : ZMod (2 * n)) = 0 := QuaternionGroup.a.inj hw
    have hpos : 0 < 2 * n := Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne n))
    have : NeZero (2 * n) := ⟨hpos.ne'⟩
    have := congrArg ZMod.val hn
    rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at this
    exact NeZero.ne n this

theorem quat_mul_ne {n : ℕ} (hn : 2 ≤ n) :
    (QuaternionGroup.a 1 : QuaternionGroup n) * QuaternionGroup.xa 0 ≠
      QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by
  rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
  intro h
  have h' : (0 - 1 : ZMod (2 * n)) = 0 + 1 := QuaternionGroup.xa.inj h
  have h2 : ((2 : ℕ) : ZMod (2 * n)) = 0 := by
    push_cast
    linear_combination -h'
  rw [ZMod.natCast_eq_zero_iff] at h2
  have : 2 * n ≤ 2 := Nat.le_of_dvd (by norm_num) h2
  omega

theorem quat_mul_self : ∀ x : QuaternionGroup 2, x * x = 1 → x = 1 ∨ x = .a 2 := by
  decide

theorem quat_pow_eq_one {n : ℕ} [NeZero n] (hn : 2 ∣ n) (x : QuaternionGroup n) :
    x ^ (2 * n) = 1 := by
  cases x with
  | a i =>
    have h : orderOf (QuaternionGroup.a i : QuaternionGroup n) ∣ 2 * n := by
      rw [QuaternionGroup.orderOf_a]
      exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    exact orderOf_dvd_iff_pow_eq_one.1 h
  | xa i =>
    have h : orderOf (QuaternionGroup.xa i : QuaternionGroup n) ∣ 2 * n := by
      rw [QuaternionGroup.orderOf_xa]
      obtain ⟨k, hk⟩ := hn
      exact ⟨k, by omega⟩
    exact orderOf_dvd_iff_pow_eq_one.1 h

theorem quaternionEight_intrinsic_center_card : Nat.card (Subgroup.center (QuaternionGroup 2)) = 2 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem quaternionGroup_eq_a_of_orderOf_eq_two {n : ℕ} [NeZero n] {c : QuaternionGroup n}
    (hc : orderOf c = 2) : c = QuaternionGroup.a n := by
  cases c with
  | a i =>
    have h2 : QuaternionGroup.a (i + i) = QuaternionGroup.a (0 : ZMod (2 * n)) := by
      rw [← QuaternionGroup.a_mul_a, ← QuaternionGroup.one_def, ← sq, ← hc, pow_orderOf_eq_one]
    have hii : i + i = 0 := QuaternionGroup.a.inj h2
    have hi0 : i ≠ 0 := by
      rintro rfl
      rw [← QuaternionGroup.one_def, orderOf_one] at hc
      exact absurd hc (by norm_num)
    have hval := ZMod.val_add i i
    rw [hii, ZMod.val_zero] at hval
    have hpos : i.val ≠ 0 := fun h => hi0 ((ZMod.val_eq_zero i).mp h)
    have hn : i.val = n := by
      have h1 : 2 * n ∣ 2 * i.val := by
        rw [two_mul i.val]
        exact Nat.dvd_of_mod_eq_zero hval.symm
      exact Nat.eq_of_dvd_of_lt_two_mul hpos (Nat.dvd_of_mul_dvd_mul_left (by norm_num) h1)
        (ZMod.val_lt i)
    rw [← ZMod.natCast_zmod_val i, hn]
  | xa i =>
    rw [QuaternionGroup.orderOf_xa] at hc
    exact absurd hc (by norm_num)

theorem quaternion_a_two_sq : (QuaternionGroup.a 2 : QuaternionGroup 2) ^ 2 = 1 := by decide

theorem quaternion_center_ne_one {n : ℕ} (hn : n ≠ 0) :
    (QuaternionGroup.a (n : ZMod (2 * n)) : QuaternionGroup n) ≠ 1 := by
  intro h
  rw [QuaternionGroup.one_def] at h
  have h' := QuaternionGroup.a.inj h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h'
  omega

theorem quaternion_central_of_mul_self : ∀ p q : QuaternionGroup 2, p * p = 1 → p * q = q * p := by decide +kernel

open QuaternionGroup in
theorem quaternion_conj {N : ℕ} :
    (xa 0 : QuaternionGroup N) * a 1 * (xa 0)⁻¹ = (a 1)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul]
  have h1 : (a 1 : QuaternionGroup N)⁻¹ = a (-1) :=
    inv_eq_of_mul_eq_one_right (by simp)
  rw [h1]
  simp

theorem quaternion_eq_one_or (q : QuaternionGroup 2) :
    q = 1 ∨ q = QuaternionGroup.a 2 ∨ q ^ 2 = QuaternionGroup.a 2 := by
  revert q
  decide

theorem quaternion_eq_or_sq_eq : ∀ q : QuaternionGroup 2, q ≠ 1 →
    q = QuaternionGroup.a 2 ∨ q ^ 2 = QuaternionGroup.a 2 := by
  decide

theorem quaternion_involution_unique : ∀ p q : QuaternionGroup 2, p * p = 1 → q * q = 1 → p ≠ 1 → q ≠ 1 →
    p = q := by decide +kernel

theorem quaternion_not_comm : ¬ ∀ g h : QuaternionGroup 2, g * h = h * g := by
  decide

theorem quaternion_pow_four : ∀ q : QuaternionGroup 2, q ^ 4 = 1 := by decide

theorem sq_eq_one_of_mem_center_quaternion {N : ℕ} (hN : 2 ≤ N) {x : QuaternionGroup N}
    (hx : x ∈ Subgroup.center (QuaternionGroup N)) : x ^ 2 = 1 := by
  have : NeZero N := ⟨by omega⟩
  cases x with
  | a i =>
    have h := Subgroup.mem_center_iff.mp hx (QuaternionGroup.xa 0)
    rw [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa] at h
    have h2 : (i : ZMod (2 * N)) + i = 0 := by
      have := QuaternionGroup.xa.inj h
      linear_combination this
    rw [sq, QuaternionGroup.a_mul_a, h2, QuaternionGroup.a_zero]
  | xa i =>
    exfalso
    have h := Subgroup.mem_center_iff.mp hx (QuaternionGroup.a 1)
    rw [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] at h
    have h2 : ((2 : ℕ) : ZMod (2 * N)) = 0 := by
      have := QuaternionGroup.xa.inj h
      push_cast
      linear_combination -this
    have := (ZMod.natCast_eq_zero_iff 2 (2 * N)).mp h2
    have := Nat.le_of_dvd (by norm_num) this
    omega

section

open QuaternionGroup
variable {m : ℕ} [NeZero m]

theorem mem_zpowers_a_one_iff (g : QuaternionGroup m) :
    g ∈ Subgroup.zpowers (a 1) ↔ ∃ j, g = a j := by
  constructor
  · intro hg
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 hg)
    exact ⟨k, a_one_pow k⟩
  · rintro ⟨j, rfl⟩
    exact Subgroup.mem_zpowers_iff.2
      ⟨(j.val : ℤ), by rw [zpow_natCast, a_one_pow, ZMod.natCast_zmod_val]⟩

end

section

open Subgroup
variable {G : Type*} [Group G] {K : Subgroup G}

theorem card_of_equiv (e : K ≃* QuaternionGroup 2) : Nat.card K = 8 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]

end

section

variable {G : Type} [Group G]

theorem mem_zpowers_of_comm {K : Subgroup G} (eK : ↥K ≃* QuaternionGroup 2) {u y : G}
    (hu : u ∈ K) (hy : y ∈ K) (hu2 : u * u ≠ 1) (hyu : y * u = u * y) :
    y = 1 ∨ y = u ∨ y = u * u ∨ y = u * u * u := by
  have key : ∀ a b : QuaternionGroup 2, a * a ≠ 1 → b * a = a * b →
      b = 1 ∨ b = a ∨ b = a * a ∨ b = a * a * a := by decide
  have h1 : eK ⟨u, hu⟩ * eK ⟨u, hu⟩ ≠ 1 := by
    rw [← map_mul, ← map_one eK]
    intro h
    exact hu2 (congrArg Subtype.val (eK.injective h))
  have h2 : eK ⟨y, hy⟩ * eK ⟨u, hu⟩ = eK ⟨u, hu⟩ * eK ⟨y, hy⟩ := by
    rw [← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext hyu
  rcases key _ _ h1 h2 with h | h | h | h
  · left
    have := congrArg (fun b => ((eK.symm b : ↥K) : G)) h
    simpa using this
  · right; left
    have := congrArg (fun b => ((eK.symm b : ↥K) : G)) h
    simpa using this
  · right; right; left
    have := congrArg (fun b => ((eK.symm b : ↥K) : G)) h
    simpa [← map_mul] using this
  · right; right; right
    have := congrArg (fun b => ((eK.symm b : ↥K) : G)) h
    simpa [← map_mul] using this

end

section

variable {K : Type*} [Group K]

theorem not_quaternion_of_mul_self {P : Subgroup K} (hexp : ∀ a ∈ P, a * a = 1) {n : ℕ}
    [NeZero n] (e : P ≃* QuaternionGroup n) : False := by
  have h4 := QuaternionGroup.orderOf_xa (n := n) 0
  rw [← e.symm.orderOf_eq] at h4
  have h2 : orderOf (e.symm (QuaternionGroup.xa 0)) ∣ 2 :=
    orderOf_dvd_of_pow_eq_one (Subtype.ext (by
      simpa [pow_two] using hexp _ (e.symm (QuaternionGroup.xa 0)).2))
  rw [h4] at h2
  norm_num at h2

end

section

variable {Y : Type} [Group Y] [Finite Y] {e : Y}

set_option linter.unusedSectionVars false in
theorem lc_card_eq_eight {J : Subgroup Y} (h : Nonempty (↥J ≃* QuaternionGroup 2)) :
    Nat.card ↥J = 8 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv]
  simp [QuaternionGroup.card]

end

section

theorem card_quat_eight {G : Type} [Group G] {R : Subgroup G} (e : ↥R ≃* QuaternionGroup 2) :
    Nat.card R = 8 := by
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]

theorem irr_quaternion_exists {Γ : Type} [Group Γ] {Φ ΦR : Subgroup Γ}
    (g : QuaternionGroup 2 →* Γ) (hg : Function.Injective g) (hΦ : ∀ x, g x ∈ Φ)
    (hdich : ∀ σ ∈ Φ, ∀ τ ∈ Φ, σ ∉ ΦR → τ ∈ ΦR ∨ σ⁻¹ * τ ∈ ΦR) :
    ∃ x : QuaternionGroup 2, g x ∈ ΦR ∧ g x ^ 2 ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hsq : ∀ x : QuaternionGroup 2, x ^ 2 ≠ 1 → g x ^ 2 ≠ 1 := by
    intro x hx h
    apply hx
    apply hg
    rw [map_pow, h, map_one]
  have hi2 : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ 2 ≠ 1 := by decide
  have hj2 : (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 2 ≠ 1 := by decide
  have hij2 : ((QuaternionGroup.a 1 : QuaternionGroup 2) * QuaternionGroup.xa 0) ^ 2 ≠ 1 := by
    decide
  have hgi : g (QuaternionGroup.a 1) ∉ ΦR := fun h => hsq _ hi2 (hcon _ h)
  have hgj : g (QuaternionGroup.xa 0) ∉ ΦR := fun h => hsq _ hj2 (hcon _ h)
  have hgij : g (QuaternionGroup.a 1 * QuaternionGroup.xa 0) ∉ ΦR :=
    fun h => hsq _ hij2 (hcon _ h)
  have hr : (g (QuaternionGroup.a 1))⁻¹ * g (QuaternionGroup.xa 0) ∈ ΦR := by
    rcases hdich _ (hΦ (QuaternionGroup.a 1)) _ (hΦ (QuaternionGroup.xa 0)) hgi with h | h
    · exact absurd h hgj
    · exact h
  have hii : g (QuaternionGroup.a 1) * g (QuaternionGroup.a 1) ∈ ΦR := by
    rcases hdich _ (hΦ (QuaternionGroup.a 1)) _
        (Φ.mul_mem (hΦ (QuaternionGroup.a 1)) (hΦ (QuaternionGroup.a 1))) hgi with h | h
    · exact h
    · rw [inv_mul_cancel_left] at h
      exact absurd h hgi
  have hprod : g (QuaternionGroup.a 1 * QuaternionGroup.xa 0) ∈ ΦR := by
    rw [map_mul]
    have e : g (QuaternionGroup.a 1) * g (QuaternionGroup.xa 0) =
        (g (QuaternionGroup.a 1) * g (QuaternionGroup.a 1)) *
          ((g (QuaternionGroup.a 1))⁻¹ * g (QuaternionGroup.xa 0)) := by group
    rw [e]
    exact ΦR.mul_mem hii hr
  exact hgij hprod

open QuaternionGroup in
theorem q8_a1_pow4 : (a 1 : QuaternionGroup 2) ^ 4 = 1 := by decide

open QuaternionGroup in
theorem q8_a1_sq_ne : (a 1 : QuaternionGroup 2) ^ 2 ≠ 1 := by decide

theorem q8_fourth : ∀ p : QuaternionGroup 2, p * p * (p * p) = 1 := by decide

theorem q8_sq' {q : QuaternionGroup 2} (h : q ^ 2 = 1) :
    q = 1 ∨ q = QuaternionGroup.a 2 := by
  revert q; decide +kernel

theorem quaternionEight_mem_intrinsic_center (q : QuaternionGroup 2) :
    q ∈ Subgroup.center (QuaternionGroup 2) ↔
      q = 1 ∨ q = QuaternionGroup.a 2 := by
  rw [Subgroup.mem_center_iff]
  exact (show ∀ q : QuaternionGroup 2,
    (∀ h : QuaternionGroup 2, h * q = q * h) ↔
      q = 1 ∨ q = QuaternionGroup.a 2 by decide) q

theorem quaternionEight_noncommutative : ¬IsMulCommutative (QuaternionGroup 2) := by
  intro h
  have he := isMulCommutative_iff.mp h
    (QuaternionGroup.a (1 : ZMod 4)) (QuaternionGroup.xa (0 : ZMod 4))
  have hn : (QuaternionGroup.a (1 : ZMod 4) : QuaternionGroup 2) *
      QuaternionGroup.xa 0 ≠ QuaternionGroup.xa 0 * QuaternionGroup.a 1 := by decide
  exact hn he

theorem quaternionGroupTwo_not_isCyclic : ¬ IsCyclic (QuaternionGroup 2) := by
  intro hcyc
  have : IsCyclic (QuaternionGroup 2) := hcyc
  have hc : IsMulCommutative (QuaternionGroup 2) := inferInstance
  exact absurd (hc.is_comm.comm (QuaternionGroup.a (1 : ZMod (2 * 2)))
    (QuaternionGroup.xa (0 : ZMod (2 * 2)))) (by decide)

theorem quaternionGroup_not_commutative_of_two_le
    (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsMulCommutative (QuaternionGroup k) := by
  intro h
  let : IsMulCommutative (QuaternionGroup k) := h
  have hcomm := (IsMulCommutative.is_comm (M := QuaternionGroup k)).comm
      (QuaternionGroup.a 1 : QuaternionGroup k)
      (QuaternionGroup.xa 0 : QuaternionGroup k)
  simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a] at hcomm
  have hbad : (-(1 : ZMod (2 * k))) = 1 := by
    simpa using QuaternionGroup.xa.inj hcomm
  have hzeroTwo : (2 : ZMod (2 * k)) = 0 := by
    calc
      (2 : ZMod (2 * k)) = 1 + 1 := by norm_num
      _ = -1 + 1 := congrArg (fun z : ZMod (2 * k) => z + 1) hbad.symm
      _ = 0 := neg_add_cancel 1
  have hdvd : 2 * k ∣ 2 :=
    (ZMod.natCast_eq_zero_iff 2 (2 * k)).mp hzeroTwo
  have hle : 2 * k ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  omega

theorem quaternion_eq_a_of_orderOf_eq_two
    (m : ℕ) [NeZero m] {q : QuaternionGroup m} (hq : orderOf q = 2) :
    q = QuaternionGroup.a (m : ZMod (2 * m)) := by
  have hm_pos : 0 < m := NeZero.pos m
  have hm_lt : m < 2 * m := by omega
  cases q with
  | xa i =>
      rw [QuaternionGroup.orderOf_xa] at hq
      omega
  | a i =>
      rw [QuaternionGroup.orderOf_a] at hq
      have hdiv_mul := Nat.div_mul_cancel (Nat.gcd_dvd_left (2 * m) i.val)
      rw [hq] at hdiv_mul
      have hgcd : Nat.gcd (2 * m) i.val = m := by omega
      have hm_dvd_i : m ∣ i.val := by
        obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (2 * m) i.val
        refine ⟨k, ?_⟩
        calc
          i.val = Nat.gcd (2 * m) i.val * k := hk
          _ = m * k := by rw [hgcd]
      obtain ⟨k, hk⟩ := hm_dvd_i
      have hi_lt : i.val < 2 * m := ZMod.val_lt i
      have hi_ne_zero : i.val ≠ 0 := by
        intro hi_zero
        have hi : i = 0 := (ZMod.val_eq_zero i).mp hi_zero
        have hq' : 2 * m / (2 * m) = 2 := by simpa [hi] using hq
        have hone : 2 * m / (2 * m) = 1 := Nat.div_self (by omega)
        omega
      have hk_ne_zero : k ≠ 0 := by
        intro hk_zero
        apply hi_ne_zero
        simp [hk, hk_zero]
      have hk_lt_two : k < 2 := by
        apply (Nat.mul_lt_mul_right hm_pos).mp
        simpa [Nat.mul_comm, hk] using hi_lt
      have hk_eq : k = 1 := by omega
      congr 1
      apply ZMod.val_injective
      simp [hk, hk_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]

lemma quaternion_square_one_iff (x : QuaternionGroup 2) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = QuaternionGroup.a 2 := by
  revert x; decide +kernel

theorem shape3_xa0_sq : (QuaternionGroup.xa 0 : QuaternionGroup 2) ^ 2 = QuaternionGroup.a 2 := by
  decide

theorem sz5e1_kfo_two_gen_quat (m : ℕ) [NeZero m] :
    ∃ x y : QuaternionGroup m, ∀ g : QuaternionGroup m,
      g ∈ Subgroup.closure ({x, y} : Set (QuaternionGroup m)) := by
  refine ⟨QuaternionGroup.a 1, QuaternionGroup.xa 0, fun g => ?_⟩
  have ha : ∀ i : ZMod (2 * m), QuaternionGroup.a i ∈
      Subgroup.closure ({QuaternionGroup.a 1, QuaternionGroup.xa 0} :
        Set (QuaternionGroup m)) := by
    intro i
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective i
    rw [← QuaternionGroup.a_one_pow]
    exact pow_mem (Subgroup.subset_closure (by simp)) k
  cases g with
  | a i => exact ha i
  | xa i =>
    have : QuaternionGroup.xa i = QuaternionGroup.xa 0 * QuaternionGroup.a i := by
      rw [QuaternionGroup.xa_mul_a, zero_add]
    rw [this]
    exact mul_mem (Subgroup.subset_closure (by simp)) (ha i)

end

end CFSG

end

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf.Q8
variable {H : Type*} [Group H]

public theorem equiv_pow_four (e : H ≃* QuaternionGroup 2) (x : H) : x ^ 4 = 1 := by
  apply e.injective
  rw [map_pow, map_one]
  exact quaternion_pow_four _

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf.Q8

namespace CFSG.LocalAnalysis.RankThreeUC
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem mem_of_forall_mul_comm_of_card_eq_two {A D : Subgroup G}
    (e : A ≃* QuaternionGroup 2) (hDA : D ≤ A) (hD : Nat.card D = 2)
    (hDc : ∀ d ∈ D, ∀ a ∈ A, a * d = d * a) {x : G} (hxA : x ∈ A)
    (hx : ∀ a ∈ A, a * x = x * a) : x ∈ D := by
  have hcentral : ∀ y : A, (∀ a ∈ A, a * (y : G) = (y : G) * a) →
      ∀ g : QuaternionGroup 2, g * e y = e y * g := by
    intro y hy g
    have h : e.symm g * y = y * e.symm g := Subtype.ext (hy (e.symm g : A) (e.symm g).2)
    simpa using congrArg e h
  have : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨d, hd1⟩ := exists_ne (1 : D)
  have hdA : (d : G) ∈ A := hDA d.2
  have hd := q8_center _
    (hcentral ⟨d, hdA⟩ fun a ha => hDc d d.2 a ha)
  have hd' : e ⟨d, hdA⟩ ≠ 1 := by
    intro h
    apply hd1
    have h' : (⟨d, hdA⟩ : A) = 1 := e.injective (by rw [h, map_one])
    exact Subtype.ext (congrArg Subtype.val h' : (d : G) = 1)
  rcases q8_center _ (hcentral ⟨x, hxA⟩ hx) with h | h
  · have h' : (⟨x, hxA⟩ : A) = 1 := e.injective (by rw [h, map_one])
    have hx1 : x = 1 := congrArg Subtype.val h'
    rw [hx1]
    exact D.one_mem
  · have h' : (⟨x, hxA⟩ : A) = ⟨d, hdA⟩ := e.injective (h.trans (hd.resolve_left hd').symm)
    have hxd : x = d := congrArg Subtype.val h'
    rw [hxd]
    exact d.2

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6E
open QuaternionGroup

public theorem q8_rel4 : (xa 0 : QuaternionGroup 2) * a 1 = (a 1) ^ 3 * xa 0 := by decide

end CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6E
