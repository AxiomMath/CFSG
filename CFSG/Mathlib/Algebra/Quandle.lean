module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Quandle`

Lemmas about notions from `Mathlib.Algebra.Quandle` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

set_option maxRecDepth 100000 in
theorem exists_cube_root_zmod9sq : ∀ z : Multiplicative (ZMod 9 × ZMod 9), z ^ 3 = 1 →
    ∃ w : Multiplicative (ZMod 9 × ZMod 9), w ^ 3 = z := by
  decide

theorem one_add_one_eq_zero_of_card_line {F : Type*} [Field F] [Fintype F] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card F = 2 ^ n) : (1 : F) + 1 = 0 := by
  have h0 : ((Fintype.card F : ℕ) : F) = 0 := Nat.cast_card_eq_zero F
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at h0
  rw [one_add_one_eq_two]
  exact pow_eq_zero_iff (by omega) |>.mp h0

theorem one_le_of_card_eq_two_pow {F : Type} [Field F] [Fintype F] {n : ℕ}
    (hF : Fintype.card F = 2 ^ n) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := Fintype.one_lt_card (α := F)
    rw [hF] at this
    norm_num at this
  · exact hn

theorem pow_nine_zmod9sq : ∀ z : Multiplicative (ZMod 9 × ZMod 9), z ^ 9 = 1 := by
  decide

theorem pow_two_pow_mod {F : Type*} [Field F] [Fintype F] {n : ℕ} (hF : Fintype.card F = 2 ^ n)
    (x : F) (k : ℕ) : x ^ 2 ^ k = x ^ 2 ^ (k % n) := by
  conv_lhs => rw [← Nat.div_add_mod k n]
  rw [pow_add, pow_mul, pow_mul, ← pow_mul, mul_comm, pow_mul, ← hF, FiniteField.pow_card_pow]

theorem torus_weight_eq {F : Type*} [Field F] [Fintype F] {n : ℕ} (hF : Fintype.card F = 2 ^ n)
    {a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : ∀ z : Fˣ, z ^ a = z ^ b) :
    a = b ∨ (a = 0 ∧ b = 2 ^ n - 1) ∨ (b = 0 ∧ a = 2 ^ n - 1) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 2 ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card, hF]
  have hmod : a ≡ b [MOD 2 ^ n - 1] := by
    rw [← hord]; exact pow_eq_pow_iff_modEq.mp (h g)
  unfold Nat.ModEq at hmod
  have key : ∀ x : ℕ, x < 2 ^ n → (x < 2 ^ n - 1 ∧ x % (2 ^ n - 1) = x) ∨
      (x = 2 ^ n - 1 ∧ x % (2 ^ n - 1) = 0) := by
    intro x hx
    by_cases hxN : x < 2 ^ n - 1
    · exact Or.inl ⟨hxN, Nat.mod_eq_of_lt hxN⟩
    · right
      have : x = 2 ^ n - 1 := by omega
      exact ⟨this, by rw [this, Nat.mod_self]⟩
  rcases key a ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;> rcases key b hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
  · left; rw [← ha2, ← hb2]; exact hmod
  · right; left; exact ⟨by rw [← ha2, hmod, hb2], hb1⟩
  · right; right; exact ⟨by rw [← hb2, ← hmod, ha2], ha1⟩
  · left; omega

theorem two_ne_zero_of_card_odd {F : Type} [Field F] [Fintype F]
    (hF : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  refine Ring.two_ne_zero fun h => ?_
  have h2 := (FiniteField.even_card_iff_char_two (F := F)).mp h
  rw [Nat.odd_iff] at hF
  omega

section

variable {K : Type*} [Field K] [Fintype K] {a : ℕ}

theorem pow_sigma_pow_theta (hK : Fintype.card K = 2 ^ (2 * a + 1)) (z : K) :
    (z ^ 2 ^ a) ^ 2 ^ (a + 1) = z := by
  rw [← pow_mul, ← pow_add, show a + (a + 1) = 2 * a + 1 by ring, ← hK, FiniteField.pow_card]

theorem pow_theta_pow_sigma (hK : Fintype.card K = 2 ^ (2 * a + 1)) (z : K) :
    (z ^ 2 ^ (a + 1)) ^ 2 ^ a = z := by
  rw [← pow_mul, ← pow_add, show a + 1 + a = 2 * a + 1 by ring, ← hK, FiniteField.pow_card]

theorem pow_theta_pow_theta (hK : Fintype.card K = 2 ^ (2 * a + 1)) (z : K) :
    (z ^ 2 ^ (a + 1)) ^ 2 ^ (a + 1) = z ^ 2 := by
  rw [← pow_mul, ← pow_add, show a + 1 + (a + 1) = (2 * a + 1) + 1 by ring, pow_succ, pow_mul,
    ← hK, FiniteField.pow_card]

end

section

theorem exists_cube_root_of_dvd {F : Type} [Field F] [Fintype F] {f : ℕ}
    (hF : Fintype.card F = 2 ^ f) (h3 : 3 ∣ 2 ^ f - 1) : ∃ ω : Fˣ, ω ≠ 1 ∧ ω ^ 3 = 1 := by
  classical
  have hcard : Fintype.card Fˣ = 2 ^ f - 1 := by rw [Fintype.card_units, hF]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨ω, hω⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hcard]; exact h3)
  refine ⟨ω, fun h => ?_, ?_⟩
  · rw [h, orderOf_one] at hω
    omega
  · rw [← hω]
    exact pow_orderOf_eq_one ω

theorem ggKGSpR_comp_mulSingle {K : Type} [Field K] {n p : ℕ}
    (χ : Multiplicative (ZMod p) →* Kˣ) (j : Fin n) (x : Multiplicative (ZMod p)) :
    (fun k => χ ((Pi.mulSingle j x : Fin n → Multiplicative (ZMod p)) k)) =
      Pi.mulSingle j (χ x) := by
  funext k
  exact Pi.apply_mulSingle (fun _ => χ) (fun _ => map_one χ) j x k

lemma j2u_one_le_of_card {E : Type} [Field E] [Fintype E] {a : ℕ}
    (hE : Fintype.card E = (2 ^ a) ^ 2) : 1 ≤ a := by
  by_contra h
  have ha : a = 0 := by omega
  subst ha
  norm_num at hE
  have := Fintype.one_lt_card (α := E)
  omega

theorem psi_four : ∀ d : Multiplicative (ZMod 4) × Multiplicative (ZMod 4), d ^ 4 = 1 := by
  decide

lemma tbB_toPerm_injective {p k : ℕ} :
    Function.Injective (MulAut.toPerm (Fin k → Multiplicative (ZMod p))) := by
  intro a b h
  exact MulEquiv.ext fun v =>
    congrArg (fun e : Equiv.Perm (Fin k → Multiplicative (ZMod p)) => e v) h

theorem two_eq_zero_of_card {F : Type} [Field F] [Fintype F] {n : ℕ}
    (hF : Fintype.card F = 2 ^ n) : (2 : F) = 0 := by
  have h := Nat.cast_card_eq_zero F
  rw [hF, Nat.cast_pow, Nat.cast_ofNat] at h
  exact (pow_eq_zero_iff'.mp h).1

section

open Equiv Equiv.Perm
variable {p : ℕ}

theorem addRight_pow_apply (a : ZMod p) (n : ℕ) (z : ZMod p) :
    ((Equiv.addRight a) ^ n) z = z + n * a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih, Equiv.coe_addRight]
    push_cast
    ring

end

end

end CFSG
