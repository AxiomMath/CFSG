module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Computability.Reduce
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum.GCD
public import Init.Classical
public import Init.Core
public import Init.Data.AC
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Basic
public import Init.Data.Int.DivMod.Bootstrap
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Pairwise
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Gcd
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.SimpLemmas
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith.Frontend

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Basic`

Lemmas about notions from `Mathlib.Algebra.Group.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u

namespace CFSG

theorem E4_mul {G : Type*} [Group G] {t τ x x' : G} (htt : t * t = 1) (hττ : τ * τ = 1)
    (hc : τ * t = t * τ) (hx : x = 1 ∨ x = t ∨ x = τ ∨ x = t * τ)
    (hx' : x' = 1 ∨ x' = t ∨ x' = τ ∨ x' = t * τ) :
    x * x' = 1 ∨ x * x' = t ∨ x * x' = τ ∨ x * x' = t * τ := by
  have h1 : ∀ z : G, t * (t * z) = z := fun z => by rw [← mul_assoc, htt, one_mul]
  have h2 : ∀ z : G, τ * (τ * z) = z := fun z => by rw [← mul_assoc, hττ, one_mul]
  have h3 : ∀ z : G, τ * (t * z) = t * (τ * z) := fun z => by rw [← mul_assoc, hc, mul_assoc]
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with rfl | rfl | rfl | rfl <;>
    simp only [mul_assoc, htt, hττ, hc, h1, h3, mul_one, one_mul, true_or, or_true]

theorem E4_sq {G : Type*} [Group G] {t τ x : G} (htt : t * t = 1) (hττ : τ * τ = 1)
    (hc : τ * t = t * τ) (hx : x = 1 ∨ x = t ∨ x = τ ∨ x = t * τ) : x * x = 1 := by
  rcases hx with rfl | rfl | rfl | rfl
  · exact mul_one 1
  · exact htt
  · exact hττ
  · calc t * τ * (t * τ) = t * (τ * t) * τ := by group
      _ = 1 := by rw [hc, ← mul_assoc, htt, one_mul, hττ]

theorem abelian_of_forall_mul_self_eq_one {G : Type*} [Group G]
    (h : ∀ x : G, x * x = 1) : IsMulCommutative G := by
  refine ⟨⟨fun x y => ?_⟩⟩
  have hx : x⁻¹ = x := inv_eq_of_mul_eq_one_right (h x)
  have hy : y⁻¹ = y := inv_eq_of_mul_eq_one_right (h y)
  have hxy : (x * y)⁻¹ = x * y := inv_eq_of_mul_eq_one_right (h (x * y))
  calc
    x * y = (x * y)⁻¹ := hxy.symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hx, hy]

theorem aux_GrOmega_zpow_mod {G : Type*} [Group G] (d : G) (hd : d ^ 3 = 1) (k : ℤ) :
    d ^ k = d ^ (k % 3) := by
  have hk : d ^ k = d ^ (k % 3 + 3 * (k / 3)) := by
    congr 1
    omega
  rw [hk, zpow_add, zpow_mul, zpow_ofNat, hd, one_zpow, mul_one]

theorem aux_LinesH_conj_zpow {G : Type*} [Group G] (X g : G) (n : ℤ) :
    X * g ^ n * X⁻¹ = (X * g * X⁻¹) ^ n :=
  conj_zpow.symm

theorem aux_TwoLines_pow_mod {G : Type*} [Group G] (x : G) (hx : x ^ 3 = 1) (n : ℕ) :
    x ^ n = x ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hx, one_pow, one_mul]

theorem braid_of_order_three {Q : Type*} [Group Q] {x y : Q} (hx : x * x = 1) (hy : y * y = 1)
    (hxy : (x * y) ^ 3 = 1) : y * x * y = x * y * x := by
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have h1 : x * y * x * (y * x * y) = 1 := by
    rw [pow_three] at hxy
    calc x * y * x * (y * x * y) = x * y * (x * y * (x * y)) := by group
      _ = 1 := hxy
  calc y * x * y = (x * y * x)⁻¹ * (x * y * x * (y * x * y)) := by group
    _ = (x * y * x)⁻¹ := by rw [h1, mul_one]
    _ = x⁻¹ * y⁻¹ * x⁻¹ := by group
    _ = x * y * x := by rw [hxi, hyi]

theorem cmt_eq_one_iff {G : Type*} [Group G] {q e : G} : q * e * q⁻¹ * e⁻¹ = 1 ↔ q * e = e * q := by
  constructor
  · intro h1
    calc q * e = (q * e * q⁻¹ * e⁻¹) * (e * q) := by group
      _ = e * q := by rw [h1, one_mul]
  · intro h1
    rw [h1]
    group

theorem comm_inv_of_comm {G : Type*} [Group G] {a b : G} (h : a * b = b * a) :
    a * b⁻¹ = b⁻¹ * a :=
  (Commute.inv_right (show Commute a b from h)).eq

theorem comm_mul_mul_eq {G : Type*} [Group G] {a b z w : G} (hzb : z * b = b * z)
    (hwa : w * a = a * w) (hzw : z * w = w * z) :
    a * z * (b * w) * (a * z)⁻¹ * (b * w)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have hwa' : w * a⁻¹ = a⁻¹ * w := (Commute.inv_right (show Commute w a from hwa)).eq
  calc a * z * (b * w) * (a * z)⁻¹ * (b * w)⁻¹ = a * (z * b) * w * z⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by
        group
    _ = a * b * (z * w) * z⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by rw [hzb]; group
    _ = a * b * (w * a⁻¹) * w⁻¹ * b⁻¹ := by rw [hzw]; group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [hwa']; group

theorem comm_mul_of_comm {G : Type} [Group G] {q a b : G}
    (hc : a * (q * b * q⁻¹ * b⁻¹) = (q * b * q⁻¹ * b⁻¹) * a) :
    q * (a * b) * q⁻¹ * (a * b)⁻¹ = (q * a * q⁻¹ * a⁻¹) * (q * b * q⁻¹ * b⁻¹) := by
  calc q * (a * b) * q⁻¹ * (a * b)⁻¹ =
      (q * a * q⁻¹ * a⁻¹) * (a * (q * b * q⁻¹ * b⁻¹)) * a⁻¹ := by group
    _ = (q * a * q⁻¹ * a⁻¹) * ((q * b * q⁻¹ * b⁻¹) * a) * a⁻¹ := by rw [hc]
    _ = (q * a * q⁻¹ * a⁻¹) * (q * b * q⁻¹ * b⁻¹) := by group

theorem comm_of_commutator_eq_one {P : Type*} [Group P] {a x : P}
    (h : a⁻¹ * x⁻¹ * a * x = 1) : a * x = x * a := by
  calc a * x = x * a * (a⁻¹ * x⁻¹ * a * x) := by group
    _ = x * a := by rw [h, mul_one]

theorem comm_of_inverts {G : Type*} [Group G] {a b y : G} (ha : a * y * a⁻¹ = y⁻¹)
    (hb : b * y * b⁻¹ = y⁻¹) : a⁻¹ * b * y = y * (a⁻¹ * b) := by
  have hb' : b * y = y⁻¹ * b := by
    rw [← hb]
    group
  have ha' : a⁻¹ * y⁻¹ = y * a⁻¹ := by
    rw [← ha]
    group
  calc a⁻¹ * b * y = a⁻¹ * (b * y) := mul_assoc _ _ _
    _ = a⁻¹ * y⁻¹ * b := by rw [hb', mul_assoc]
    _ = y * a⁻¹ * b := by rw [ha']
    _ = y * (a⁻¹ * b) := mul_assoc _ _ _

theorem comm_rel {M : Type*} [Group M] {a b : M} (h : a * b = b * a) :
    a * b * a⁻¹ * b⁻¹ = 1 := by
  rw [h]
  group

theorem comm_split {G : Type*} [Group G] {a b c d : G} (hac : Commute a c) (had : Commute a d)
    (hbc : Commute b c) (hbd : Commute b d) :
    (a * c) * (b * d) * (a * c)⁻¹ * (b * d)⁻¹ = (a * b * a⁻¹ * b⁻¹) * (c * d * c⁻¹ * d⁻¹) := by
  have hY : Commute a (c * d * c⁻¹) := (hac.mul_right had).mul_right hac.inv_right
  have hZ : Commute b (c * d * c⁻¹ * d⁻¹) :=
    ((hbc.mul_right hbd).mul_right hbc.inv_right).mul_right hbd.inv_right
  calc (a * c) * (b * d) * (a * c)⁻¹ * (b * d)⁻¹
      = a * (c * b) * (d * c⁻¹) * a⁻¹ * d⁻¹ * b⁻¹ := by group
    _ = a * b * ((c * d * c⁻¹) * a⁻¹) * d⁻¹ * b⁻¹ := by rw [← hbc.eq]; group
    _ = a * b * (a⁻¹ * (c * d * c⁻¹)) * d⁻¹ * b⁻¹ := by rw [hY.inv_left.eq.symm]
    _ = a * b * a⁻¹ * ((c * d * c⁻¹ * d⁻¹) * b⁻¹) := by group
    _ = a * b * a⁻¹ * (b⁻¹ * (c * d * c⁻¹ * d⁻¹)) := by rw [hZ.inv_left.eq.symm]
    _ = (a * b * a⁻¹ * b⁻¹) * (c * d * c⁻¹ * d⁻¹) := by group

theorem commutatorElement_eq_of_commute {G : Type*} [Group G] {y₁ y₂ d₁ d₂ : G}
    (hy : Commute y₁ y₂) (h₁₁ : Commute y₁ d₁) (h₁₂ : Commute y₁ d₂) (h₂₁ : Commute y₂ d₁)
    (h₂₂ : Commute y₂ d₂) :
    y₁ * d₁ * (y₂ * d₂) * (y₁ * d₁)⁻¹ * (y₂ * d₂)⁻¹ = d₁ * d₂ * d₁⁻¹ * d₂⁻¹ := by
  have e1 : y₁ * d₁ * (y₂ * d₂) = y₁ * y₂ * (d₁ * d₂) := h₂₁.symm.mul_mul_mul_comm y₁ d₂
  have e2 : y₂ * d₂ * (y₁ * d₁) = y₂ * y₁ * (d₂ * d₁) := h₁₂.symm.mul_mul_mul_comm y₂ d₁
  have hY : Commute (y₁ * y₂) (d₁ * d₂ * (d₂ * d₁)⁻¹) := by
    have h1 : Commute (y₁ * y₂) d₁ := h₁₁.mul_left h₂₁
    have h2 : Commute (y₁ * y₂) d₂ := h₁₂.mul_left h₂₂
    exact (h1.mul_right h2).mul_right (h2.mul_right h1).inv_right
  calc y₁ * d₁ * (y₂ * d₂) * (y₁ * d₁)⁻¹ * (y₂ * d₂)⁻¹
      = (y₁ * d₁ * (y₂ * d₂)) * (y₂ * d₂ * (y₁ * d₁))⁻¹ := by group
    _ = (y₁ * y₂) * (d₁ * d₂ * (d₂ * d₁)⁻¹) * (y₁ * y₂)⁻¹ := by
        rw [e1, e2, ← hy.eq]
        group
    _ = d₁ * d₂ * (d₂ * d₁)⁻¹ := by rw [hY.eq, mul_inv_cancel_right]
    _ = d₁ * d₂ * d₁⁻¹ * d₂⁻¹ := by group

theorem commutator_eq_of_commute {G : Type*} [Group G] {z₁ z₂ a b : G} (h1a : Commute z₁ a)
    (h1b : Commute z₁ b) (h2a : Commute z₂ a) (h2b : Commute z₂ b) (h12 : Commute z₁ z₂) :
    z₁ * a * (z₂ * b) * (z₁ * a)⁻¹ * (z₂ * b)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have k1 : Commute z₁ (z₂ * b * a⁻¹) := (h12.mul_right h1b).mul_right h1a.inv_right
  have k2 : Commute z₂ (a * b * a⁻¹ * b⁻¹) :=
    ((h2a.mul_right h2b).mul_right h2a.inv_right).mul_right h2b.inv_right
  calc z₁ * a * (z₂ * b) * (z₁ * a)⁻¹ * (z₂ * b)⁻¹
      = (z₁ * a) * (z₂ * b * a⁻¹) * z₁⁻¹ * b⁻¹ * z₂⁻¹ := by group
    _ = a * (z₁ * (z₂ * b * a⁻¹)) * z₁⁻¹ * b⁻¹ * z₂⁻¹ := by rw [h1a.eq]; group
    _ = (a * z₂) * (b * a⁻¹ * b⁻¹) * z₂⁻¹ := by rw [k1.eq]; group
    _ = z₂ * (a * b * a⁻¹ * b⁻¹) * z₂⁻¹ := by rw [← h2a.eq]; group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [k2.eq, mul_inv_cancel_right]

theorem commutator_mul_commute {G : Type*} [Group G] {g₁ g₂ z₁ z₂ : G}
    (h2 : Commute z₁ g₂) (h3 : Commute z₂ g₁) (h5 : Commute z₁ z₂) :
    (g₁ * z₁) * (g₂ * z₂) * (g₁ * z₁)⁻¹ * (g₂ * z₂)⁻¹ = g₁ * g₂ * g₁⁻¹ * g₂⁻¹ := by
  calc (g₁ * z₁) * (g₂ * z₂) * (g₁ * z₁)⁻¹ * (g₂ * z₂)⁻¹
      = g₁ * (z₁ * g₂) * z₂ * z₁⁻¹ * g₁⁻¹ * z₂⁻¹ * g₂⁻¹ := by group
    _ = g₁ * (g₂ * z₁) * z₂ * z₁⁻¹ * g₁⁻¹ * z₂⁻¹ * g₂⁻¹ := by rw [h2.eq]
    _ = g₁ * g₂ * (z₁ * z₂ * z₁⁻¹) * g₁⁻¹ * z₂⁻¹ * g₂⁻¹ := by group
    _ = g₁ * g₂ * z₂ * g₁⁻¹ * z₂⁻¹ * g₂⁻¹ := by rw [h5.eq]; group
    _ = g₁ * g₂ * (z₂ * g₁⁻¹ * z₂⁻¹) * g₂⁻¹ := by group
    _ = g₁ * g₂ * g₁⁻¹ * g₂⁻¹ := by rw [h3.inv_right.eq]; group

theorem commute_conj {G : Type} [Group G] {a c : G} (h : G) (hac : a * c = c * a) :
    (h * a * h⁻¹) * (h * c * h⁻¹) = (h * c * h⁻¹) * (h * a * h⁻¹) := by
  calc (h * a * h⁻¹) * (h * c * h⁻¹) = h * (a * c) * h⁻¹ := by group
    _ = h * (c * a) * h⁻¹ := by rw [hac]
    _ = (h * c * h⁻¹) * (h * a * h⁻¹) := by group

theorem commute_conj_iff' {G : Type*} [Group G] (g a b : G) :
    Commute (g * a * g⁻¹) (g * b * g⁻¹) ↔ Commute a b := by
  rw [commute_iff_eq, commute_iff_eq,
    show g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ by group,
    show g * b * g⁻¹ * (g * a * g⁻¹) = g * (b * a) * g⁻¹ by group, mul_left_inj, mul_right_inj]

theorem commute_iff_conj_eq {G : Type*} [Group G] {g x : G} : g * x = x * g ↔ g * x * g⁻¹ = x :=
  ⟨fun h => by rw [h, mul_assoc, mul_inv_cancel, mul_one], fun h => by
    calc g * x = g * x * g⁻¹ * g := by group
      _ = x * g := by rw [h]⟩

theorem commute_inv_mul_of_conj_eq {X : Type*} [Group X] {w k₀ k : X}
    (h : k₀ * k * k₀⁻¹ = w * k * w⁻¹) : Commute (w⁻¹ * k₀) k := by
  calc w⁻¹ * k₀ * k = w⁻¹ * (k₀ * k * k₀⁻¹) * k₀ := by group
    _ = w⁻¹ * (w * k * w⁻¹) * k₀ := by rw [h]
    _ = k * (w⁻¹ * k₀) := by group

theorem commute_of_commute_zpow {G : Type*} [Group G] {g y : G} (hg : g ^ 3 = 1) {a : ℤ}
    (ha : ¬ (3 : ℤ) ∣ a) (h : Commute y (g ^ a)) : Commute y g := by
  have h3 : (3 : ℤ) ∣ a * a - 1 := by
    have : (3 : ℤ) ∣ a - 1 ∨ (3 : ℤ) ∣ a + 1 := by omega
    rcases this with h1 | h1
    · exact (h1.mul_right (a + 1)).trans (by rw [show (a - 1) * (a + 1) = a * a - 1 by ring])
    · exact (h1.mul_left (a - 1)).trans (by rw [show (a - 1) * (a + 1) = a * a - 1 by ring])
  obtain ⟨m, hm⟩ := h3
  have hg' : g ^ (3 : ℤ) = 1 := by rw [zpow_ofNat]; exact hg
  have e : (g ^ a) ^ a = g := by
    rw [← zpow_mul, show a * a = 1 + 3 * m by omega, zpow_add, zpow_one, zpow_mul, hg',
      one_zpow, mul_one]
  rw [← e]
  exact h.zpow_right a

theorem commute_of_involutions {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (hxy : (x * y) ^ 2 = 1) : Commute x y := by
  have h : (x * y) * (x * y) = 1 := by rw [← pow_two]; exact hxy
  have h1 : x * y = (x * y)⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right hy] at h1
  exact h1

theorem commute_of_sq_mul_eq_one {G : Type*} [Group G] {a b : G} (ha : a ^ 2 = 1)
    (hb : b ^ 2 = 1) (hab : (a * b) ^ 2 = 1) : Commute a b := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← sq, ha])
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by rw [← sq, hb])
  have h : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_left (by rw [← sq, hab])
  rw [mul_inv_rev, ha', hb'] at h
  exact h.symm

theorem conj_comm_iff_gen {G : Type*} [Group G] (d g a : G) :
    a * g = g * a ↔ (d⁻¹ * a * d) * (d⁻¹ * g * d) = (d⁻¹ * g * d) * (d⁻¹ * a * d) := by
  constructor
  · intro h
    calc d⁻¹ * a * d * (d⁻¹ * g * d) = d⁻¹ * (a * g) * d := by group
      _ = d⁻¹ * (g * a) * d := by rw [h]
      _ = d⁻¹ * g * d * (d⁻¹ * a * d) := by group
  · intro h
    calc a * g = d * (d⁻¹ * a * d * (d⁻¹ * g * d)) * d⁻¹ := by group
      _ = d * (d⁻¹ * g * d * (d⁻¹ * a * d)) * d⁻¹ := by rw [h]
      _ = g * a := by group

theorem conj_comm_of {G : Type*} [Group G] (b p c : G) (h : p * c = c * p) :
    (b * p * b⁻¹) * (b * c * b⁻¹) = (b * c * b⁻¹) * (b * p * b⁻¹) := by
  calc (b * p * b⁻¹) * (b * c * b⁻¹) = b * (p * c) * b⁻¹ := by group
    _ = b * (c * p) * b⁻¹ := by rw [h]
    _ = _ := by group

theorem conj_conj_comm {G : Type*} [Group G] {x y : G} (hxy : x * y = y * x) (h : G) :
    x * (y * h * y⁻¹) * x⁻¹ = y * (x * h * x⁻¹) * y⁻¹ := by
  have h1 : x * y * x⁻¹ = y := by rw [hxy]; group
  calc x * (y * h * y⁻¹) * x⁻¹
      = (x * y * x⁻¹) * (x * h * x⁻¹) * (x * y * x⁻¹)⁻¹ := by group
    _ = y * (x * h * x⁻¹) * y⁻¹ := by rw [h1]

theorem conj_conj_comm_of_commute {M : Type*} [Group M] {t n : M} (htn : Commute t n) (a : M) :
    t * (n * a * n⁻¹) * t⁻¹ = n * (t * a * t⁻¹) * n⁻¹ := by
  have h1 : t * n = n * t := htn.eq
  have h2 : n⁻¹ * t⁻¹ = t⁻¹ * n⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, h1]
  calc t * (n * a * n⁻¹) * t⁻¹ = (t * n) * a * (n⁻¹ * t⁻¹) := by group
    _ = (n * t) * a * (t⁻¹ * n⁻¹) := by rw [h1, h2]
    _ = n * (t * a * t⁻¹) * n⁻¹ := by group

theorem conj_eq_iff_commute {G : Type*} [Group G] {x y : G} : x * y * x⁻¹ = y ↔ x * y = y * x := by
  constructor
  · intro h
    calc x * y = x * y * x⁻¹ * x := by group
      _ = y * x := by rw [h]
  · intro h
    rw [h, mul_inv_cancel_right]

theorem conj_eq_mul_of_conj_eq_mul {G : Type} [Group G] {x t' z : G}
    (h : x * t' * x⁻¹ = t' * z) (ht2 : t' * t' = 1) (hxz : x * z = z * x) :
    t' * x * t'⁻¹ = x * z := by
  have ht' : t'⁻¹ = t' := inv_eq_of_mul_eq_one_right ht2
  have h1 : x * t' = t' * z * x := by
    calc x * t' = x * t' * x⁻¹ * x := by group
      _ = t' * z * x := by rw [h]
  calc t' * x * t'⁻¹ = t' * (x * t') := by rw [ht', mul_assoc]
    _ = t' * (t' * z * x) := by rw [h1]
    _ = (t' * t') * z * x := by group
    _ = z * x := by rw [ht2, one_mul]
    _ = x * z := hxz.symm

theorem conj_eq_of_commute {G : Type} [Group G] {X c : G} (h : X * c = c * X) : X⁻¹ * c * X = c := by
  calc X⁻¹ * c * X = X⁻¹ * (c * X) := by group
    _ = X⁻¹ * (X * c) := by rw [← h]
    _ = c := by group

theorem conj_eq_of_cube {G : Type*} [Group G] {t s : G} (ht : t * t = 1) (hs : s * s = 1)
    (h3 : (t * s) ^ 3 = 1) : (t * s) * t * (t * s)⁻¹ = s := by
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have e : (t * s) * t * (t * s)⁻¹ = (t * s) ^ 3 * s := by
    rw [mul_inv_rev, hti, hsi]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, hs, mul_one]
  rw [e, h3, one_mul]

theorem conj_eq_one_iff' {M : Type} [Group M] (m a : M) : m * a * m⁻¹ = 1 ↔ a = 1 := by
  constructor
  · intro h
    have := congrArg (fun t => m⁻¹ * t * m) h
    simpa [mul_assoc] using this
  · intro h
    rw [h]
    simp

theorem conj_eq_one_iff_gen {M : Type*} [Group M] (g r : M) : g⁻¹ * r * g = 1 ↔ r = 1 := by
  constructor
  · intro h
    calc r = g * (g⁻¹ * r * g) * g⁻¹ := by group
      _ = 1 := by rw [h, mul_one, mul_inv_cancel]
  · intro h
    rw [h, mul_one, inv_mul_cancel]

theorem conj_eq_self_of_mul_eq {G : Type*} [Group G] {a r : G} (h : a * r = r * a) :
    r * a * r⁻¹ = a := by
  rw [← h, mul_inv_cancel_right]

theorem conj_frob_eq {G : Type*} [Group G] (s g z : G) :
    s * g * z * (s * g)⁻¹ = s * (g * z * g⁻¹) * s⁻¹ := by group

theorem conj_id_one {K : Type*} [Group K] (k z : K) : k⁻¹ * (k * z * k⁻¹) * k = z := by group

theorem conj_inv_comm {G : Type*} [Group G] {x z : G} (g : G) (h : x * z = z * x) :
    g⁻¹ * x * g * (g⁻¹ * z * g) = g⁻¹ * z * g * (g⁻¹ * x * g) := by
  calc g⁻¹ * x * g * (g⁻¹ * z * g) = g⁻¹ * (x * z) * g := by group
    _ = g⁻¹ * (z * x) * g := by rw [h]
    _ = g⁻¹ * z * g * (g⁻¹ * x * g) := by group

theorem conj_inv_conj_eq {G : Type*} [Group G] (c h : G) : c⁻¹ * (c * h * c⁻¹) * c⁻¹⁻¹ = h := by
  group

theorem conj_inv_eq {G : Type*} [Group G] (n a : G) : n * a⁻¹ * n⁻¹ = (n * a * n⁻¹)⁻¹ := by
  group

theorem conj_inv_mul_comm {G : Type*} [Group G] {h w d : G} (hwe : w * (h * d * h⁻¹) =
    (h * d * h⁻¹) * w) : h⁻¹ * w * h * d = d * (h⁻¹ * w * h) := by
  calc h⁻¹ * w * h * d = h⁻¹ * (w * (h * d * h⁻¹)) * h := by group
    _ = h⁻¹ * ((h * d * h⁻¹) * w) * h := by rw [hwe]
    _ = d * (h⁻¹ * w * h) := by group

theorem conj_inv_of_cent {G : Type*} [Group G] {w b : G} (h : w * b * w⁻¹ = b) :
    w⁻¹ * b * w = b := by
  calc w⁻¹ * b * w = w⁻¹ * (w * b * w⁻¹) * w := by rw [h]
    _ = b := by group

theorem conj_inv_of_inv {G : Type*} [Group G] {g t : G} (h : g * t * g⁻¹ = t⁻¹) :
    g⁻¹ * t * g = t⁻¹ := by
  have h3 : g⁻¹ * t⁻¹ * g = t := by
    calc g⁻¹ * t⁻¹ * g = g⁻¹ * (g * t * g⁻¹) * g := by rw [h]
      _ = t := by group
  calc g⁻¹ * t * g = (g⁻¹ * t⁻¹ * g)⁻¹ := by group
    _ = t⁻¹ := by rw [h3]

theorem conj_list_prod {G : Type*} [Group G] (n : G) :
    ∀ l : List G, n * l.prod * n⁻¹ = (l.map fun x => n * x * n⁻¹).prod
  | [] => by simp
  | x :: l => by
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← conj_list_prod n l]
    group

theorem conj_list_prod_map {G ι : Type*} [Group G] (g : G) (L : List ι) (f : ι → G) :
    g * (L.map f).prod * g⁻¹ = (L.map fun i => g * f i * g⁻¹).prod := by
  have h := map_list_prod (MulAut.conj g) (L.map f)
  simp only [MulAut.conj_apply, List.map_map] at h
  exact h

theorem conj_mul3 {G : Type*} [Group G] (c x y z : G) :
    c * (x * y * z) * c⁻¹ = (c * x * c⁻¹) * (c * y * c⁻¹) * (c * z * c⁻¹) := by group

theorem conj_mul_comm {Y : Type} [Group Y] {g a q : Y} (hg : g * q = q * g)
    (ha : a * q = q * a) : g * a * g⁻¹ * q = q * (g * a * g⁻¹) := by
  have hg' : g⁻¹ * q = q * g⁻¹ := (Commute.inv_left (hg : Commute g q)).eq
  calc g * a * g⁻¹ * q = g * a * (g⁻¹ * q) := by group
    _ = g * (a * q) * g⁻¹ := by rw [hg']; group
    _ = g * q * a * g⁻¹ := by rw [ha]; group
    _ = q * (g * a * g⁻¹) := by rw [hg]; group

theorem conj_mul_conj_comm {G : Type*} [Group G] {a b : G} (g : G) (h : a * b = b * a) :
    (g * a * g⁻¹) * (g * b * g⁻¹) = (g * b * g⁻¹) * (g * a * g⁻¹) := by
  calc (g * a * g⁻¹) * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group
    _ = g * (b * a) * g⁻¹ := by rw [h]
    _ = (g * b * g⁻¹) * (g * a * g⁻¹) := by group

theorem conj_mul_conj_inv {G : Type*} [Group G] (h a b : G) :
    (h * a * h⁻¹) * (h * b * h⁻¹) = h * (a * b) * h⁻¹ := by group

theorem conj_mul_eq_of_conj {G : Type*} [Group G] {c t w : G} (hc : c * w * c⁻¹ = w)
    (ht : t * w * t⁻¹ = w) : c * t * w * (c * t)⁻¹ = w := by
  rw [mul_inv_rev, show c * t * w * (t⁻¹ * c⁻¹) = c * (t * w * t⁻¹) * c⁻¹ by group, ht, hc]

theorem conj_mul_mul_mul {G : Type*} [Group G] (a b c x : G) :
    a * b * c * x * (a * b * c)⁻¹ = a * (b * (c * x * c⁻¹) * b⁻¹) * a⁻¹ := by
  group

theorem conj_mul_of {G : Type*} [Group G] {y z e z' e' : G} (hz : y * z * y⁻¹ = z')
    (he : y * e * y⁻¹ = e') : y * (z * e) * y⁻¹ = z' * e' := by
  rw [← hz, ← he]
  group

theorem conj_mul_right {G : Type*} [Group G] (A B X : G) :
    (A * B)⁻¹ * X * (A * B) = B⁻¹ * (A⁻¹ * X * A) * B := by group

theorem conj_mul_self_eq_one {G : Type*} [Group G] {c x : G} (hx : x * x = 1) :
    c * x * c⁻¹ * (c * x * c⁻¹) = 1 := by
  rw [show c * x * c⁻¹ * (c * x * c⁻¹) = c * (x * x) * c⁻¹ by group, hx, mul_one,
    mul_inv_cancel]

theorem conj_mul_self_of {G : Type*} [Group G] (g y : G) (hy : y * y = 1) :
    g * y * g⁻¹ * (g * y * g⁻¹) = 1 := by
  calc g * y * g⁻¹ * (g * y * g⁻¹) = g * (y * y) * g⁻¹ := by group
    _ = 1 := by rw [hy]; group

theorem conj_ofFn_prod {G : Type*} [Group G] (p : G) {k : ℕ} (v : Fin k → G) :
    p * (List.ofFn v).prod * p⁻¹ = (List.ofFn fun j => p * v j * p⁻¹).prod := by
  have h := map_list_prod (MulAut.conj p).toMonoidHom (List.ofFn v)
  rw [List.map_ofFn] at h
  exact h

theorem conj_of_braid {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (hxy : x * y * x = y * x * y) : x * y * x * (x * y)⁻¹ = y := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right hy, hxy]
  calc y * x * y * (y * x) = y * x * (y * y) * x := by simp only [mul_assoc]
    _ = y := by rw [hy, mul_one, mul_assoc, hx, mul_one]

theorem conj_pow_W {G : Type} [Group G] (a b : G) (n : ℕ) :
    (a * b * a⁻¹) ^ n = a * b ^ n * a⁻¹ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (a * b * a⁻¹) k, ih, pow_succ b k]
    simp only [mul_assoc, inv_mul_cancel_left]

theorem conj_pow_eq_nat {G : Type} [Group G] (D B : G) (s : ℕ) :
    D * B ^ s * D⁻¹ = (D * B * D⁻¹) ^ s := by
  induction s with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      calc D * (B ^ n * B) * D⁻¹ = (D * B ^ n * D⁻¹) * (D * B * D⁻¹) := by group
        _ = (D * B * D⁻¹) ^ n * (D * B * D⁻¹) := by rw [ih]

theorem conj_pow_gl {M : Type*} [Group M] (h D : M) (n : ℕ) :
    (h * D * h⁻¹) ^ n = h * D ^ n * h⁻¹ := by
  rw [← conj_pow]

theorem conj_pow_mul_left {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (n : ℕ) :
    a * (a * b) ^ n * a⁻¹ = ((a * b) ^ n)⁻¹ := by
  have hconj : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb]
    calc a * (a * b) * a = (a * a) * (b * a) := by group
      _ = b * a := by rw [ha, one_mul]
  have h := conj_pow (a := a) (b := a * b) (i := n)
  rw [hconj, inv_pow] at h
  exact h.symm

theorem conj_pow_scalar {G : Type*} [Group G] {g a u : G} (hu : ∀ x : G, x * u = u * x)
    (h : g * a * g⁻¹ = u * a) (k : ℕ) : g ^ k * a * (g ^ k)⁻¹ = u ^ k * a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : g * u ^ k = u ^ k * g := (Commute.pow_right (show Commute g u from hu g) k).eq
    calc g ^ (k + 1) * a * (g ^ (k + 1))⁻¹ = g * (g ^ k * a * (g ^ k)⁻¹) * g⁻¹ := by
          rw [pow_succ']
          group
      _ = g * (u ^ k * a) * g⁻¹ := by rw [ih]
      _ = (g * u ^ k * g⁻¹) * (g * a * g⁻¹) := by group
      _ = u ^ k * (u * a) := by rw [hc, mul_inv_cancel_right, h]
      _ = u ^ (k + 1) * a := by rw [pow_succ, mul_assoc]

theorem conj_pow_succ' {G : Type*} [Group G] (c a : G) (k : ℕ) :
    c ^ (k + 1) * a * (c ^ (k + 1))⁻¹ = c * (c ^ k * a * (c ^ k)⁻¹) * c⁻¹ := by
  rw [pow_succ']; group

theorem conj_pow_three {G : Type} [Group G] {c a : G} (hc : c ^ 3 = 1) :
    (a * c * a⁻¹) ^ 3 = 1 := by
  rw [conj_pow, hc, mul_one, mul_inv_cancel]

theorem conj_step {G : Type*} [Group G] (a v : G) (n : ℕ) :
    a * (a ^ n * v * (a ^ n)⁻¹) * a⁻¹ = a ^ (n + 1) * v * (a ^ (n + 1))⁻¹ := by
  rw [pow_succ']
  group

theorem conj_t_conj_of_commute {G : Type*} [Group G] {q g w : G} (h : g * q = q * g) :
    q * (g * w * g⁻¹) * q⁻¹ = g * (q * w * q⁻¹) * g⁻¹ := by
  calc q * (g * w * g⁻¹) * q⁻¹ = (q * g) * w * (q * g)⁻¹ := by group
    _ = (g * q) * w * (g * q)⁻¹ := by rw [h]
    _ = g * (q * w * q⁻¹) * g⁻¹ := by group

theorem conj_zpow_of_inv {G : Type} [Group G] {a y : G} (hyinv : y * a * y⁻¹ = a⁻¹) (k : ℤ) :
    y * a ^ k * y⁻¹ = a ^ (-k) := by
  rw [zpow_neg, ← inv_zpow, ← hyinv, conj_zpow]

theorem cox_symm {G : Type*} [Group G] {x y : G} {m : ℕ} (h : (x * y) ^ m = 1) :
    (y * x) ^ m = 1 := by
  have e : y * x = x⁻¹ * (x * y) * (x⁻¹)⁻¹ := by group
  rw [e, conj_pow, h, mul_one, mul_inv_cancel]

theorem coxeter_w_sq {M : Type*} [Group M] {a b : M} (ha : a * a = 1) (hb : b * b = 1) :
    (a * b * a) * (a * b * a) = 1 := by
  calc (a * b * a) * (a * b * a) = a * b * (a * a) * b * a := by group
    _ = 1 := by rw [ha, mul_one, mul_assoc a b b, hb, mul_one, ha]

theorem ct2_sq_sq_eq {G : Type*} [Group G] {g : G} (hg3 : g ^ 3 = 1) : g ^ 2 * g ^ 2 = g := by
  rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_add, hg3, one_mul, pow_one]

theorem dihedral_conj_pow {G : Type*} [Group G] {t u : G} (ht : t * t = 1) (hu : u * u = 1)
    {m : ℕ} (h : (t * u) ^ (2 * m + 1) = 1) : (t * u) ^ m * t * ((t * u) ^ m)⁻¹ = u := by
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hui : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have h1 : t * (t * u) * t⁻¹ = (t * u)⁻¹ := by
    rw [mul_inv_rev, hti, hui, ← mul_assoc, ht, one_mul]
  have h2 : t * (t * u) ^ m * t⁻¹ = ((t * u) ^ m)⁻¹ := by
    rw [← conj_pow, h1, inv_pow]
  have h3 : (t * u) ^ (2 * m) = (t * u)⁻¹ := by
    rw [pow_succ] at h
    exact eq_inv_of_mul_eq_one_left h
  symm
  calc u = (t * u)⁻¹ * t := by rw [mul_inv_rev, hti, hui, mul_assoc, ht, mul_one]
    _ = (t * u) ^ m * (t * u) ^ m * t := by rw [← pow_add, ← two_mul, h3]
    _ = (t * u) ^ m * t * (t * (t * u) ^ m * t⁻¹) := by
        rw [hti]
        simp only [mul_assoc]
        rw [← mul_assoc t t, ht, one_mul]
    _ = (t * u) ^ m * t * ((t * u) ^ m)⁻¹ := by rw [h2]

theorem eb_eq_of_mul_eq_one {G : Type*} [Group G] {c r : G} (hcc : c * c = 1) (h : c * r = 1) :
    r = c := by
  rw [eq_inv_of_mul_eq_one_right h, inv_eq_of_mul_eq_one_right hcc]

theorem eq_conj_of_mul_eq {G : Type*} [Group G] {s a r : G} (h : s * a = r * s) :
    r = s * a * s⁻¹ := by
  rw [h, mul_inv_cancel_right]

theorem eq_of_conj_eq {G : Type*} [Group G] {g δ : G} (h : g * δ * g⁻¹ = δ) :
    δ * g = g * δ := (mul_inv_eq_iff_eq_mul.1 h).symm

theorem eq_of_mul_eq_one_of_sq {G : Type*} [CommGroup G] (sq : ∀ x : G, x * x = 1) {a b : G}
    (h : a * b = 1) : a = b := by
  calc a = a * (b * b) := by rw [sq b, mul_one]
    _ = a * b * b := by rw [mul_assoc]
    _ = b := by rw [h, one_mul]

theorem eq_one_of_cube_sq {G : Type*} [Group G] {x : G} (h3 : x ^ 3 = 1) (h2 : x ^ 2 = 1) :
    x = 1 := by
  calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
    _ = 1 := by rw [h3, h2]; group

theorem eq_one_of_eq_inv_of_pow_three {G : Type*} [Group G] {x : G} (h3 : x ^ 3 = 1)
    (hx : x = x⁻¹) : x = 1 := by
  have h2 : x * x = 1 := mul_eq_one_iff_eq_inv.mpr hx
  calc x = x * (x * x) := by rw [h2, mul_one]
    _ = x ^ 3 := (pow_three x).symm
    _ = 1 := h3

theorem eq_one_of_pow_eq_one_of_coprime {M : Type*} [Group M] {x : M} {a b : ℕ}
    (hab : Nat.Coprime a b) (ha : x ^ a = 1) (hb : x ^ b = 1) : x = 1 := by
  have h1 : orderOf x ∣ a := orderOf_dvd_of_pow_eq_one ha
  have h2 : orderOf x ∣ b := orderOf_dvd_of_pow_eq_one hb
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hab h1 h2)

theorem eq_one_of_pow_three_of_mul_self {H : Type*} [Group H] {p : H} (h3 : p ^ 3 = 1) (h2 : p * p = 1) :
    p = 1 := by
  calc p = p ^ 3 * (p * p)⁻¹ := by group
    _ = 1 := by rw [h3, h2]; simp

theorem eq_one_of_sq_cube {G : Type*} [Group G] {x : G} (h2 : x * x = 1) (h3 : x ^ 3 = 1) :
    x = 1 := by
  calc x = x ^ 3 * (x * x)⁻¹ := by group
    _ = 1 := by rw [h3, h2, inv_one, mul_one]

theorem eq_one_of_sq_of_cube {G : Type*} [Group G] {z : G} (h2 : z ^ 2 = 1)
    (h3 : z ^ 3 = 1) : z = 1 := by
  rw [show z = z ^ 3 * (z ^ 2)⁻¹ by group, h2, h3, inv_one, mul_one]

theorem exp_two_comm {M : Type} [Group M] (hM : ∀ x : M, x * x = 1) (x y : M) :
    x * y = y * x := by
  have hinv : ∀ z : M, z⁻¹ = z := fun z => inv_eq_of_mul_eq_one_right (hM z)
  calc x * y = (x * y)⁻¹ := (hinv _).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [hinv, hinv]

theorem fi24in_conj_comm_iff {G : Type*} [Group G] (g h c : G) :
    (g⁻¹ * h * g) * c = c * (g⁻¹ * h * g) ↔ h * (g * c * g⁻¹) = (g * c * g⁻¹) * h := by
  constructor <;> intro H
  · calc h * (g * c * g⁻¹) = g * ((g⁻¹ * h * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * h * g)) * g⁻¹ := by rw [H]
      _ = (g * c * g⁻¹) * h := by group
  · calc (g⁻¹ * h * g) * c = g⁻¹ * (h * (g * c * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * c * g⁻¹) * h) * g := by rw [H]
      _ = c * (g⁻¹ * h * g) := by group

theorem graphType_cube_expand {G : Type*} [Group G] (x Q : G) :
    (x * Q) ^ 3 = x * (Q * x * Q⁻¹) * (Q * (Q * x * Q⁻¹) * Q⁻¹) * Q ^ 3 := by
  rw [pow_three']
  group

theorem iii_e_mul_e {G : Type*} [Group G] {x : G} (h : x * x = 1) (z : G) :
    x * (x * z) = z := by
  rw [← mul_assoc, h, one_mul]

theorem inv_comm_of {G : Type*} [Group G] {n t : G} (h : n * t = t * n) : n⁻¹ * t = t * n⁻¹ :=
  calc n⁻¹ * t = n⁻¹ * (t * n) * n⁻¹ := by rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one]
    _ = n⁻¹ * (n * t) * n⁻¹ := by rw [h]
    _ = t * n⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]

theorem inv_conj_comm_iff {G : Type*} [Group G] (g a b : G) :
    (g⁻¹ * a * g) * (g⁻¹ * b * g) = (g⁻¹ * b * g) * (g⁻¹ * a * g) ↔ a * b = b * a := by
  have h1 : (g⁻¹ * a * g) * (g⁻¹ * b * g) = g⁻¹ * (a * b) * g := by group
  have h2 : (g⁻¹ * b * g) * (g⁻¹ * a * g) = g⁻¹ * (b * a) * g := by group
  rw [h1, h2, mul_right_cancel_iff, mul_left_cancel_iff]

theorem inv_conj_eq_self_of_commute {P : Type*} [Group P] {x u : P} (h : x * u = u * x) :
    x⁻¹ * u * x = u := by
  rw [mul_assoc, ← h, inv_mul_cancel_left]

theorem inv_eq_sq {G : Type*} [Group G] {x : G} (hx : x ^ 3 = 1) : x⁻¹ = x ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hx)

theorem inv_mul_inv_of_cube {G : Type*} [Group G] {g : G} (h : g ^ 3 = 1) :
    g⁻¹ * g⁻¹ = g := by
  calc g⁻¹ * g⁻¹ = g⁻¹ * g⁻¹ * g ^ 3 := by rw [h, mul_one]
    _ = g := by group

theorem inv_mul_pow_mul {G : Type*} [Group G] (g y : G) (m : ℕ) :
    g⁻¹ * y ^ m * g = (g⁻¹ * y * g) ^ m := by
  have e := map_pow (MulAut.conj g⁻¹) y m
  simp only [MulAut.conj_apply, inv_inv] at e
  exact e

theorem inv_mul_zpow {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (j : ℤ) : a * (a * b) ^ j = (a * b) ^ (-j) * a := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have h1 : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    rw [ha', mul_inv_rev, ha', hb', ← mul_assoc, ha, one_mul]
  have h2 : a * (a * b) ^ j * a⁻¹ = (a * b) ^ (-j) := by
    have := map_zpow (MulAut.conj a) (a * b) j
    simp only [MulAut.conj_apply] at this
    rw [this, h1, zpow_neg, inv_zpow]
  calc a * (a * b) ^ j = a * (a * b) ^ j * a⁻¹ * a := by group
    _ = (a * b) ^ (-j) * a := by rw [h2]

theorem inv_of_sq {G : Type*} [Group G] {A H : G} (hA : A * A = 1) (hH : H * (A * (H * A)) = 1) :
    A * H * A⁻¹ = H⁻¹ := by
  have hA' : A⁻¹ = A := (eq_inv_of_mul_eq_one_left hA).symm
  rw [hA']
  have : H * (A * H * A) = 1 := by rw [← hH]; group
  exact eq_inv_of_mul_eq_one_right this

theorem iter_conj {G : Type*} [Group G] {w x c : G} (h : w * x * w⁻¹ = x * c)
    (hc : w * c = c * w) (j : ℕ) : w ^ j * x * (w ^ j)⁻¹ = x * c ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc' : w * c ^ j * w⁻¹ = c ^ j := by
      rw [(Commute.pow_right hc j).eq, mul_inv_cancel_right]
    calc w ^ (j + 1) * x * (w ^ (j + 1))⁻¹ = w * (w ^ j * x * (w ^ j)⁻¹) * w⁻¹ := by group
      _ = w * (x * c ^ j) * w⁻¹ := by rw [ih]
      _ = (w * x * w⁻¹) * (w * c ^ j * w⁻¹) := by group
      _ = x * c ^ (j + 1) := by rw [h, hc', mul_assoc, ← pow_succ']

theorem iterate_conj {G : Type*} [Group G] (g w : G) (n : ℕ) :
    (fun v => g * v * g⁻¹)^[n] w = g ^ n * w * (g ^ n)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ']
    group

theorem k4_comm_of_comm_one {X : Type} [Group X] {a b : X} (h : a * b * a⁻¹ * b⁻¹ = 1) :
    b * a = a * b := by
  have h1 : a * b * a⁻¹ = b := mul_inv_eq_one.1 h
  have h2 : a * b = b * a := (mul_inv_eq_iff_eq_mul.1 h1)
  exact h2.symm

theorem klein_ab_sq {G : Type*} [Group G] {a b : G} (ha : a * a = 1) (hb : b * b = 1)
    (hab : b * a = a * b) : a * b * (a * b) = 1 := by
  rw [mul_assoc, ← mul_assoc b a b, hab, mul_assoc a b b, hb, mul_one, ha]

theorem klein_aba {G : Type} [Group G] {α a₀ : G} (hα : α * α = 1)
    (h5 : α * a₀ = a₀ * α) : α * a₀ * α = a₀ := by
  rw [h5, mul_assoc, hα, mul_one]

theorem klein_mul {M : Type*} [Group M] {a b x y : M} (ha : a * a = 1) (hb : b * b = 1)
    (hab : a * b = b * a) (hx : x = 1 ∨ x = a ∨ x = b ∨ x = a * b)
    (hy : y = 1 ∨ y = a ∨ y = b ∨ y = a * b) :
    x * y = 1 ∨ x * y = a ∨ x * y = b ∨ x * y = a * b := by
  have ha' : ∀ z, a * (a * z) = z := fun z => by rw [← mul_assoc, ha, one_mul]
  have hba : b * a = a * b := hab.symm
  have hba' : ∀ z, b * (a * z) = a * (b * z) := fun z => by rw [← mul_assoc, hba, mul_assoc]
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [mul_assoc, ha, hb, ha', hba, hba', mul_one, one_mul, true_or, or_true]

theorem list_prod_conj {G : Type*} [Group G] (g : G) (l : List G) :
    (l.map fun s => g * s * g⁻¹).prod = g * l.prod * g⁻¹ := by
  induction l with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    group

theorem list_prod_map_mul_of_pairwise {G : Type*} [Group G] {α : Type*} (l : List α)
    (f g : α → G) (h : l.Pairwise fun a b => Commute (g a) (f b)) :
    (l.map fun a => f a * g a).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨ha, hl⟩ := h
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      List.prod_cons, ih hl]
    have hc : Commute (g a) (l.map f).prod :=
      Commute.list_prod_right _ _ (fun b hb => by
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
        exact ha x hx)
    calc f a * g a * ((l.map f).prod * (l.map g).prod)
        = f a * (g a * (l.map f).prod) * (l.map g).prod := by group
      _ = f a * ((l.map f).prod * g a) * (l.map g).prod := by rw [hc.eq]
      _ = f a * (l.map f).prod * (g a * (l.map g).prod) := by group

theorem mul_comm_of_mul_mul_eq_one {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (h : x * y * x * y = 1) : x * y = y * x := by
  have h' : x * y = (x * y)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using h)
  rwa [mul_inv_rev, inv_eq_of_mul_eq_one_right hy, inv_eq_of_mul_eq_one_right hx] at h'

theorem mul_conj_comm {G : Type*} [Group G] {g t a : G} (ht : g * t = t * g) (ha : g * a = a * g) :
    g * (t * a * t⁻¹) = (t * a * t⁻¹) * g := by
  have ht' : g * t⁻¹ = t⁻¹ * g := by
    calc g * t⁻¹ = t⁻¹ * (t * g) * t⁻¹ := by group
      _ = t⁻¹ * (g * t) * t⁻¹ := by rw [ht]
      _ = t⁻¹ * g := by group
  calc g * (t * a * t⁻¹) = t * (g * a) * t⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, ht, mul_assoc t g a]
    _ = t * a * (g * t⁻¹) := by rw [ha]; group
    _ = (t * a * t⁻¹) * g := by rw [ht']; group

theorem mul_conj_commute {G : Type*} [Group G] {a b h : G} (ha : a * h = h * a)
    (hb : b * h = h * b) : a * b * a⁻¹ * h = h * (a * b * a⁻¹) := by
  have ha' : a⁻¹ * h = h * a⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha, mul_inv_cancel_right]
  calc a * b * a⁻¹ * h = a * b * (h * a⁻¹) := by rw [mul_assoc, ha']
    _ = a * (b * h) * a⁻¹ := by group
    _ = a * (h * b) * a⁻¹ := by rw [hb]
    _ = (a * h) * b * a⁻¹ := by group
    _ = h * (a * b * a⁻¹) := by rw [ha]; group

theorem mul_conj_inv_cancel {G : Type*} [Group G] (g u : G) : g * (g⁻¹ * u * g) * g⁻¹ = u := by group

theorem mul_pow_mul_inv {M : Type*} [Group M] (g a : M) (n : ℕ) :
    g * a ^ n * g⁻¹ = (g * a * g⁻¹) ^ n :=
  conj_pow.symm

theorem mul_sq_eq_one {G : Type*} [Group G] {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (h : x * y = y * x) : (x * y) ^ 2 = 1 := by
  have hc : Commute x y := h
  rw [hc.mul_pow, hx, hy, one_mul]

theorem mul_z_z {G : Type} [Group G] {a z : G} (hz2 : z * z = 1) : a * z * z = a := by
  rw [mul_assoc, hz2, mul_one]

theorem ne_inv_of_three {M : Type*} [Group M] {x : M} (h3 : x ^ 3 = 1) (h1 : x ≠ 1) :
    x ≠ x⁻¹ := by
  intro h
  apply h1
  have h2 : x ^ 2 = 1 := by
    rw [sq]
    nth_rewrite 2 [h]
    exact mul_inv_cancel x
  calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
    _ = 1 := by rw [h3, h2]; simp

theorem ofFn_prod_mul_eq {G : Type*} [Group G] :
    ∀ {n : ℕ} (t y : Fin n → G), (∀ l l', l ≠ l' → Commute (t l) (y l')) →
      (List.ofFn fun l => t l * y l).prod = (List.ofFn t).prod * (List.ofFn y).prod
  | 0, _, _, _ => by simp
  | n + 1, t, y, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, ofFn_prod_mul_eq (fun l => t l.succ) (fun l => y l.succ)
        fun l l' hne => h _ _ fun e => hne (Fin.succ_injective _ e)]
    have hc : Commute (y 0) (List.ofFn fun l => t l.succ).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨l, rfl⟩ := List.mem_ofFn.1 hx
        exact (h l.succ 0 (Fin.succ_ne_zero l)).symm
    rw [mul_assoc (t 0), ← mul_assoc (y 0), hc.eq]
    group

theorem one_of_eq_mul_inv {G : Type*} [Group G] {a b c : G} (h : b = c) (e : a = b * c⁻¹) :
    a = 1 := by
  rw [e, h, mul_inv_cancel]

theorem pow_conj_eq_mul_pow {G : Type*} [Group G] {k r a : G} (hkr : k * r * k⁻¹ = r * a)
    (hka : k * a * k⁻¹ = a) (n : ℕ) : k ^ n * r * (k ^ n)⁻¹ = r * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hkan : k * a ^ n * k⁻¹ = a ^ n := by
      rw [← MulAut.conj_apply, map_pow, MulAut.conj_apply, hka]
    calc k ^ (n + 1) * r * (k ^ (n + 1))⁻¹ = k * (k ^ n * r * (k ^ n)⁻¹) * k⁻¹ := by
          rw [pow_succ']; group
      _ = (k * r * k⁻¹) * (k * a ^ n * k⁻¹) := by rw [ih]; group
      _ = r * a ^ (n + 1) := by rw [hkr, hkan, pow_succ']; group

theorem pow_conj_eq_of_conj_eq {G : Type*} [Group G] {a t c : G} (hc : a * t * a⁻¹ = c * t) (hac : a * c = c * a)
    (n : ℕ) : a ^ n * t * (a ^ n)⁻¹ = c ^ n * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcn : a * c ^ n = c ^ n * a := (Commute.pow_right (hac : Commute a c) n).eq
    calc a ^ (n + 1) * t * (a ^ (n + 1))⁻¹ = a * (a ^ n * t * (a ^ n)⁻¹) * a⁻¹ := by group
      _ = a * (c ^ n * t) * a⁻¹ := by rw [ih]
      _ = (a * c ^ n) * t * a⁻¹ := by group
      _ = c ^ n * (a * t * a⁻¹) := by rw [hcn]; group
      _ = c ^ (n + 1) * t := by rw [hc]; group

theorem pow_conj_eq_pow_mul {G : Type} [Group G] {y q w : G} (hq : y * q * y⁻¹ = w * q)
    (hyw : y * w = w * y) (k : ℕ) : y ^ k * q * (y ^ k)⁻¹ = w ^ k * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hykw : y * w ^ k = w ^ k * y := (Commute.pow_right hyw k).eq
    calc y ^ (k + 1) * q * (y ^ (k + 1))⁻¹ = y * (y ^ k * q * (y ^ k)⁻¹) * y⁻¹ := by
          rw [pow_succ']
          group
      _ = y * (w ^ k * q) * y⁻¹ := by rw [ih]
      _ = (y * w ^ k) * (y⁻¹ * (y * q * y⁻¹)) := by group
      _ = (w ^ k * y) * (y⁻¹ * (w * q)) := by rw [hykw, hq]
      _ = w ^ (k + 1) * q := by
          rw [pow_succ]
          group

theorem pow_conj_fix {G : Type*} [Group G] {g x : G} (h : g * x * g⁻¹ = x) (m : ℕ) :
    g ^ m * x * (g ^ m)⁻¹ = x := by
  have hc : Commute g x := mul_inv_eq_iff_eq_mul.mp h
  exact mul_inv_eq_iff_eq_mul.mpr ((hc.pow_left m).eq)

theorem pow_fin_add {G : Type*} [Group G] {g : G} (hg : g ^ 2 = 1) (a b : Fin 2) :
    g ^ ((a + b : Fin 2) : ℕ) = g ^ (a : ℕ) * g ^ (b : ℕ) := by
  fin_cases a <;> fin_cases b <;> simp [← pow_two, hg]

theorem pow_four_eq_one_of_mul_self {G : Type*} [Group G] {s : G} (h : s * s = 1) : s ^ 4 = 1 := by
  calc s ^ 4 = (s * s) ^ 2 := by rw [← sq, ← pow_mul]
    _ = 1 := by rw [h, one_pow]

theorem pow_four_eq_one_of_sq {G : Type*} [Group G] {t : G} (h : t * t * (t * t) = 1) :
    t ^ 4 = 1 := by
  calc t ^ 4 = t * t * (t * t) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = 1 := h

theorem pow_four_of_mul_self_eq_one {G : Type} [Group G] {g : G} (hg : g * g = 1) :
    g ^ 4 = 1 := by
  calc g ^ 4 = (g * g) * (g * g) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = 1 := by rw [hg, one_mul]

theorem pow_mod_of {G : Type*} [Group G] {a : G} {p : ℕ} (ha : a ^ p = 1) (i : ℕ) :
    a ^ i = a ^ (i % p) := by
  conv_lhs => rw [← Nat.mod_add_div i p, pow_add, pow_mul, ha, one_pow, mul_one]

theorem pow_odd_inv {G : Type*} [Group G] {x c : G} (hx : x * c * x⁻¹ = c⁻¹) (m : ℕ) :
    x ^ (2 * m + 1) * c * (x ^ (2 * m + 1))⁻¹ = c⁻¹ := by
  have hx2 : x ^ 2 * c * (x ^ 2)⁻¹ = c := by
    calc x ^ 2 * c * (x ^ 2)⁻¹ = x * (x * c * x⁻¹) * x⁻¹ := by rw [sq]; group
      _ = c := by rw [hx, show x * c⁻¹ * x⁻¹ = (x * c * x⁻¹)⁻¹ by group, hx, inv_inv]
  have hpow : ∀ m : ℕ, x ^ (2 * m) * c * (x ^ (2 * m))⁻¹ = c := by
    intro m
    induction m with
    | zero => group
    | succ m ih =>
      calc x ^ (2 * (m + 1)) * c * (x ^ (2 * (m + 1)))⁻¹
          = x ^ 2 * (x ^ (2 * m) * c * (x ^ (2 * m))⁻¹) * (x ^ 2)⁻¹ := by
            rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]; group
        _ = c := by rw [ih, hx2]
  calc x ^ (2 * m + 1) * c * (x ^ (2 * m + 1))⁻¹
      = x * (x ^ (2 * m) * c * (x ^ (2 * m))⁻¹) * x⁻¹ := by rw [pow_succ']; group
    _ = c⁻¹ := by rw [hpow, hx]

theorem pow_pow_eq_self {G : Type} [Group G] {y : G} (h : y ^ 3 = 1) : (y ^ 2) ^ 2 = y := by
  rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h, one_mul]

theorem pow_three_of_braid {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (h : x * y * x = y * x * y) : (x * y) ^ 3 = 1 := by
  calc (x * y) ^ 3 = (x * y * x) * (y * x * y) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (y * x * y) * (y * x * y) := by rw [h]
    _ = y * x * (y * y) * x * y := by group
    _ = 1 := by rw [hy, mul_one, mul_assoc y x x, hx, mul_one, hy]

theorem pow_two_mul {Q : Type*} [Group Q] {a : Q} (ha : a ^ 3 = 1) : a * a * (a * a) = a := by
  calc a * a * (a * a) = a ^ 3 * a := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = a := by rw [ha, one_mul]

theorem prod_mul_self {G : Type*} [Group G] {x y w : G} (hx : x * x = 1) (hy : y * y = 1)
    (hw : w * w = 1) (hxy : x * y = y * x) (hxw : x * w = w * x) (hyw : y * w = w * y) :
    x * y * w * (x * y * w) = 1 := by
  calc x * y * w * (x * y * w) = x * y * (w * x) * y * w := by group
    _ = x * y * (x * w) * y * w := by rw [← hxw]
    _ = x * (y * x) * w * y * w := by group
    _ = x * (x * y) * w * y * w := by rw [← hxy]
    _ = x * x * y * (w * y) * w := by group
    _ = x * x * y * (y * w) * w := by rw [← hyw]
    _ = (x * x) * (y * y) * (w * w) := by group
    _ = 1 := by rw [hx, hy, hw]; group

theorem prod_ofFn_four {G : Type*} [Group G] (e : Fin 4 → G) (a : Fin 4 → Fin 2) :
    (List.ofFn fun i => e i ^ (a i : ℕ)).prod =
      e 0 ^ (a 0 : ℕ) * (e 1 ^ (a 1 : ℕ) * (e 2 ^ (a 2 : ℕ) * e 3 ^ (a 3 : ℕ))) := by
  simp [List.ofFn_succ]

theorem qp_commute_of_invol {H : Type} [Group H] {x y : H} (hx : x * x = 1) (hy : y * y = 1)
    (hxy : (x * y) ^ 2 = 1) : Commute x y := by
  have hx' : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hy' : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have h1 : x * y = (x * y)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_two]; exact hxy)
  rw [mul_inv_rev, hx', hy'] at h1
  exact h1

theorem rt_conj_comm {G : Type*} [Group G] {p g h : G} (e : g * h = h * g) :
    p * g * p⁻¹ * (p * h * p⁻¹) = p * h * p⁻¹ * (p * g * p⁻¹) := by
  calc p * g * p⁻¹ * (p * h * p⁻¹) = p * (g * h) * p⁻¹ := by group
    _ = p * (h * g) * p⁻¹ := by rw [e]
    _ = p * h * p⁻¹ * (p * g * p⁻¹) := by group

theorem sq_conj_eq {G : Type*} [Group G] (g x : G) :
    g ^ 2 * x * (g ^ 2)⁻¹ = g * (g * x * g⁻¹) * g⁻¹ := by
  simp only [pow_two, mul_inv_rev, mul_assoc]

theorem sq_eq_of_rel {A : Type*} [Group A] (hc : ∀ x y : A, x * y = y * x) {za zb w s : A}
    (h : za * (w * s) = (zb * za) * (w⁻¹ * s)) : w * w = zb := by
  let _ : CommGroup A := { ‹Group A› with mul_comm := hc }
  have h1 : za * s * (w * w) = za * s * zb := by
    calc za * s * (w * w) = (za * (w * s)) * w := by ac_rfl
      _ = ((zb * za) * (w⁻¹ * s)) * w := by rw [h]
      _ = (za * s) * zb * (w⁻¹ * w) := by ac_rfl
      _ = za * s * zb := by rw [inv_mul_cancel, mul_one]
  exact mul_left_cancel h1

theorem tconj_pow {G : Type} [Group G] {σ : G} (hσσ : σ * σ = 1) (a : G) (k : ℕ) :
    σ * a ^ k * σ = (σ * a * σ) ^ k := by
  have hσinv : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσσ
  have hc : ∀ b, σ * b * σ = MulAut.conj σ b := fun b => by rw [MulAut.conj_apply, hσinv]
  rw [hc, hc, map_pow]

theorem three_dvd_of_zpow_eq_one {G : Type*} [Group G] {ω : G} (hω3 : ω ^ 3 = 1)
    (hω1 : ω ≠ 1) {m : ℤ} (h : ω ^ m = 1) : (3 : ℤ) ∣ m := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h2 := orderOf_dvd_iff_zpow_eq_one.2 h
  rw [orderOf_eq_prime hω3 hω1] at h2
  exact_mod_cast h2

theorem three_ne_of_sq {G : Type*} [Group G] {x : G} (hx : x * x ≠ 1) :
    (1 : G) ≠ x * x ∧ (1 : G) ≠ x ∧ x * x ≠ x := by
  refine ⟨fun h => hx h.symm, fun h => hx (by rw [← h, one_mul]), fun h => hx ?_⟩
  have h1 : x = 1 := mul_left_cancel (a := x) (by rw [h, mul_one])
  rw [h1, one_mul]

theorem twDec_conj_eq_of_commute {G : Type*} [Group G] {a b : G} (h : Commute a b) : a * b * a⁻¹ = b := by
  rw [h.eq, mul_inv_cancel_right]

theorem xi_inv_conj {A : Type*} [Group A] {q : A} (hqq : q * q = 1) (x : A) :
    q * x⁻¹ * q = (q * x * q)⁻¹ := by
  have hqi : q⁻¹ = q := inv_eq_of_mul_eq_one_right hqq
  rw [mul_inv_rev, mul_inv_rev, hqi]
  group

theorem xi_mul_conj {A : Type*} [Group A] {q : A} (hqq : q * q = 1) (x y : A) :
    q * (x * y) * q = (q * x * q) * (q * y * q) := by
  calc q * (x * y) * q = q * x * (q * q) * y * q := by rw [hqq]; group
    _ = (q * x * q) * (q * y * q) := by group

theorem zpow_cases {G : Type*} [Group G] {a : G} (ha3 : a ^ 3 = 1) (i : ℤ) :
    a ^ i = 1 ∨ a ^ i = a ∨ a ^ i = a⁻¹ := by
  have h3 : a ^ (3 : ℤ) = 1 := by exact_mod_cast ha3
  obtain ⟨q, r, hr0, hr3, rfl⟩ : ∃ q r : ℤ, 0 ≤ r ∧ r < 3 ∧ i = 3 * q + r :=
    ⟨i / 3, i % 3, by omega, by omega, by omega⟩
  rw [zpow_add, zpow_mul, h3, one_zpow, one_mul]
  interval_cases r
  · left
    exact zpow_zero a
  · right; left
    exact zpow_one a
  · right; right
    rw [show (2 : ℤ) = 3 + -1 by norm_num, zpow_add, h3, one_mul, zpow_neg_one]

theorem zpow_cases_of_pow_three {G : Type*} [Group G] {z : G} (h3 : z ^ 3 = 1)
    (hz1 : z ≠ 1) (m : ℤ) : z ^ m = 1 ∨ z ^ m = z ∨ z ^ m = z ^ 2 := by
  have hord : orderOf z = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h3) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hz1
    · exact h
  have hm : z ^ (m % 3) = z ^ m := by
    have := zpow_mod_orderOf z m
    rw [hord] at this
    exact_mod_cast this
  have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hr with h | h | h
  · left
    rw [← hm, h, zpow_zero]
  · right; left
    rw [← hm, h, zpow_one]
  · right; right
    rw [← hm, h]
    simp

theorem zpow_eq_natpow_mod {M : Type*} [Group M] {σ : M} (h3 : σ ^ 3 = 1) (i : ℤ) :
    σ ^ i = σ ^ (i % 3).toNat := by
  rw [zpow_eq_zpow_emod i (n := 3) (by exact_mod_cast h3), ← zpow_natCast,
    Int.toNat_of_nonneg (by omega)]

theorem zpow_eq_of_pow_three {K : Type*} [Group K] {x : K} (hx : x ^ 3 = 1) (k : ℤ) :
    x ^ k = 1 ∨ x ^ k = x ∨ x ^ k = x ^ 2 := by
  have h3 : x ^ (3 : ℤ) = 1 := by simpa using hx
  rw [zpow_eq_zpow_emod k h3]
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> simp

theorem zpow_eq_one_of_dvd {G : Type*} [Group G] {p : ℕ} {y : G} (hy : y ^ p = 1) {j : ℤ}
    (hj : (p : ℤ) ∣ j) : y ^ j = 1 := by
  obtain ⟨c, rfl⟩ := hj
  rw [zpow_mul, zpow_natCast, hy, one_zpow]

theorem zpow_eq_one_of_three_dvd {G : Type*} [Group G] {g : G} (hg : g ^ 3 = 1) {a : ℤ}
    (ha : (3 : ℤ) ∣ a) : g ^ a = 1 := by
  obtain ⟨m, rfl⟩ := ha
  rw [zpow_mul, zpow_ofNat, hg, one_zpow]

theorem zpow_eq_pow_fin {G : Type*} [Group G] {y : G} (hy : y ^ 3 = 1) (j : ℤ) :
    ∃ i : Fin 3, y ^ j = y ^ (i : ℕ) := by
  refine ⟨⟨(j % 3).toNat, by omega⟩, ?_⟩
  rw [zpow_eq_zpow_emod j (n := 3) (by simpa using hy), ← zpow_natCast,
    Int.toNat_of_nonneg (by omega)]

theorem zpow_eq_pow_nat {G : Type} [Group G] {f : G} (hf : f ^ 3 = 1) (m : ℤ) :
    ∃ n : ℕ, f ^ m = f ^ n := by
  refine ⟨(m % 3).toNat, ?_⟩
  have hm : (((m % 3).toNat : ℕ) : ℤ) = m % 3 :=
    Int.toNat_of_nonneg (Int.emod_nonneg m (by norm_num))
  have h3 : f ^ (3 : ℤ) = 1 := by simpa using hf
  rw [← zpow_natCast, hm]
  have hdecomp : m = m % 3 + 3 * (m / 3) := by omega
  conv_lhs => rw [hdecomp]
  rw [zpow_add, zpow_mul, h3, one_zpow, mul_one]

theorem zpow_eq_pow_natMod {G : Type*} [Group G] {g : G} {p : ℕ} (hp : 0 < p) (hg : g ^ p = 1)
    (i : ℤ) : g ^ i = g ^ (i % p).toNat := by
  have h1 : i = (p : ℤ) * (i / p) + i % p := (Int.mul_ediv_add_emod i p).symm
  have h2 : (0 : ℤ) ≤ i % p := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  conv_lhs => rw [h1]
  rw [zpow_add, zpow_mul, zpow_natCast, hg, one_zpow, one_mul, ← zpow_natCast,
    Int.toNat_of_nonneg h2]

theorem zpow_eq_zpow_of_dvd {G : Type*} [Group G] {ζ : G} (h3 : ζ ^ 3 = 1) {m n : ℤ}
    (h : (3 : ℤ) ∣ m - n) : ζ ^ m = ζ ^ n := by
  obtain ⟨k, hk⟩ := h
  rw [show m = n + 3 * k by omega, zpow_add, zpow_mul, show (ζ ^ (3 : ℤ)) = 1 by
    rw [zpow_ofNat, h3], one_zpow, mul_one]

theorem zpow_mul_eq_of_inv {G : Type} [Group G] {a b : G} (hba : b * a * b⁻¹ = a⁻¹) (k : ℤ) :
    a ^ k * b = b * a ^ (-k) := by
  have h1 : b * a ^ (-k) * b⁻¹ = a ^ k := by
    rw [← conj_zpow, hba, inv_zpow', neg_neg]
  calc a ^ k * b = (b * a ^ (-k) * b⁻¹) * b := by rw [h1]
    _ = b * a ^ (-k) := by simp [mul_assoc]

theorem zpow_pow_three {M : Type*} [Group M] {a : M} (h : a ^ 3 = 1) (i : ℤ) : (a ^ i) ^ 3 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h, one_zpow]

theorem zpw_odd {Q : Type*} [Group Q] {a : Q} (ha : a * a = 1) (k : ℕ) :
    a ^ (2 * k + 1) = a := by
  rw [pow_succ, pow_mul, pow_two, ha, one_pow, one_mul]

section

open Equiv
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commute_conj_iff_L6 (g x y : G) : Commute (g * x * g⁻¹) (g * y * g⁻¹) ↔ Commute x y := by
  constructor
  · intro h
    have := h.map (MulAut.conj g⁻¹).toMonoidHom
    simpa [MulAut.conj_apply, mul_assoc] using this
  · intro h
    have := h.map (MulAut.conj g).toMonoidHom
    simpa [MulAut.conj_apply, mul_assoc] using this

end

section

open Equiv Equiv.Perm
variable {G : Type} [Group G]

theorem sec41_conj_sq {g t : G} (ht : t * t = 1) : g * t * g⁻¹ * (g * t * g⁻¹) = 1 := by
  calc g * t * g⁻¹ * (g * t * g⁻¹) = g * (t * t) * g⁻¹ := by group
    _ = 1 := by rw [ht]; group

end

section

open Equiv Equiv.Perm Subgroup
variable {G : Type} [Group G]

theorem commute_of_inv {a b : G} (h : a * b⁻¹ = b⁻¹ * a) : a * b = b * a := by
  calc a * b = b * (b⁻¹ * a) * b := by group
    _ = b * (a * b⁻¹) * b := by rw [h]
    _ = b * a := by group

end

section

open Equiv Subgroup
variable {G : Type*} [Group G] {r : G} {j : G}

theorem pow_mul_eq_mul_inv (hj : j * r * j⁻¹ = r⁻¹) (k : ℕ) : r ^ k * j = j * (r ^ k)⁻¹ := by
  have h1 : j * r ^ k * j⁻¹ = (r ^ k)⁻¹ := by rw [← conj_pow, hj, inv_pow]
  have h2 : j * (r ^ k)⁻¹ * j⁻¹ = r ^ k := by
    rw [show j * (r ^ k)⁻¹ * j⁻¹ = (j * r ^ k * j⁻¹)⁻¹ by group, h1, inv_inv]
  calc r ^ k * j = j * (r ^ k)⁻¹ * j⁻¹ * j := by rw [h2]
    _ = j * (r ^ k)⁻¹ := by group

end

section

open Subgroup
variable {A : Type*} [Group A]

theorem conj_zpow_of_rel {t u : A} (hu : u * t * u⁻¹ = t⁻¹) (i : ℤ) :
    u * t ^ i * u⁻¹ = t ^ (-i) := by
  rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, hu, inv_zpow']

end

section

open Subgroup
variable {E : Type*} [Group E]

theorem od_comm_scalar {a b z w : E} (hz : ∀ g : E, z * g = g * z)
    (hw : ∀ g : E, w * g = g * w) :
    a * z * (b * w) * (a * z)⁻¹ * (b * w)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  calc a * z * (b * w) * (a * z)⁻¹ * (b * w)⁻¹
      = a * (z * (b * w * z⁻¹)) * a⁻¹ * (w⁻¹ * b⁻¹) := by group
    _ = a * (b * w * z⁻¹ * z) * a⁻¹ * (w⁻¹ * b⁻¹) := by rw [hz (b * w * z⁻¹)]
    _ = a * (b * (w * (a⁻¹ * w⁻¹))) * b⁻¹ := by group
    _ = a * (b * (a⁻¹ * w⁻¹ * w)) * b⁻¹ := by rw [hw (a⁻¹ * w⁻¹)]
    _ = a * b * a⁻¹ * b⁻¹ := by group

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem comm_t_mul (x y t : G) :
    x * y * t * (x * y)⁻¹ * t⁻¹ = x * (y * t * y⁻¹ * t⁻¹) * x⁻¹ * (x * t * x⁻¹ * t⁻¹) := by
  group

theorem conj_mul_self_conj (g x : G) : g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group

theorem crossed_mul {t x y : G} (ht : t * t = 1)
    (hy : (x⁻¹ * t * x * t) * y = y * (x⁻¹ * t * x * t)) :
    (x * y)⁻¹ * t * (x * y) * t = (x⁻¹ * t * x * t) * (y⁻¹ * t * y * t) := by
  have h1 : y⁻¹ * (x⁻¹ * t * x * t) * y = x⁻¹ * t * x * t := by
    rw [mul_assoc, hy]; group
  calc (x * y)⁻¹ * t * (x * y) * t = y⁻¹ * x⁻¹ * t * x * (t * t) * y * t := by
        rw [ht]; group
    _ = y⁻¹ * (x⁻¹ * t * x * t) * y * (y⁻¹ * t * y * t) := by group
    _ = (x⁻¹ * t * x * t) * (y⁻¹ * t * y * t) := by rw [h1]

theorem inv_conj_pow {w c : G} (h : w⁻¹ * c * w = c⁻¹) (s : ℕ) :
    w⁻¹ * c ^ s * w = (c ^ s)⁻¹ := by
  have := conj_pow (a := w⁻¹) (b := c) (i := s)
  rw [inv_inv] at this
  rw [← this, h, inv_pow]

theorem inv_eq_pow_three {y : G} (hy : y ^ 4 = 1) : y⁻¹ = y ^ 3 := by
  rw [inv_eq_iff_mul_eq_one, ← pow_succ', hy]

theorem pow_inv_of_pow_three {g : G} (h : g ^ 3 = 1) (i : ℕ) : (g ^ i)⁻¹ = g ^ (2 * i) := by
  refine inv_eq_of_mul_eq_one_right ?_
  have e3 : i + 2 * i = 3 * i := by ring
  rw [← pow_add, e3, pow_mul, h, one_pow]

end

section

open Subgroup
variable {G : Type} [Group G]

theorem commute_of_comm_eq_one {r y : G} (h : r * y * r⁻¹ * y⁻¹ = 1) : Commute r y :=
  mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)

theorem conj_mul_eq_mul_conj (x r s : G) : x * (r * s) * x⁻¹ = (x * r * x⁻¹) * (x * s * x⁻¹) := by group

theorem coord_mul_a {a v w : G} {j k : ℤ} (hv : v * a * v⁻¹ = a ^ j) (hw : w * a * w⁻¹ = a ^ k) :
    (v * w) * a * (v * w)⁻¹ = a ^ (j * k) := by
  calc (v * w) * a * (v * w)⁻¹ = v * (w * a * w⁻¹) * v⁻¹ := by group
    _ = v * a ^ k * v⁻¹ := by rw [hw]
    _ = (v * a * v⁻¹) ^ k := conj_zpow.symm
    _ = (a ^ j) ^ k := by rw [hv]
    _ = a ^ (j * k) := by rw [← zpow_mul]

theorem inv_conj_mul_self {h v : G} (hv : v * v = 1) : h⁻¹ * v * h * (h⁻¹ * v * h) = 1 := by
  rw [show h⁻¹ * v * h * (h⁻¹ * v * h) = h⁻¹ * (v * v) * h by group, hv]
  group

theorem inv_conj_zpow (r w : G) (i : ℤ) : r⁻¹ * w ^ i * r = (r⁻¹ * w * r) ^ i := by
  have h := conj_zpow (i := i) (a := r⁻¹) (b := w)
  rw [inv_inv] at h
  exact h.symm

theorem ksm_sig_ne_one {g x : G} (hx : x ≠ 1) : g * x * g⁻¹ ≠ 1 :=
  fun h => hx (mul_eq_left.mp (mul_inv_eq_one.mp h))

theorem mul_commutator_mul_eq {a b z z' : G} (h1 : z * b = b * z) (h2 : z * z' = z' * z)
    (h3 : z' * a⁻¹ = a⁻¹ * z') :
    a * z * (b * z') * (a * z)⁻¹ * (b * z')⁻¹ = a * b * a⁻¹ * b⁻¹ :=
  calc a * z * (b * z') * (a * z)⁻¹ * (b * z')⁻¹
      = a * (z * b) * z' * z⁻¹ * a⁻¹ * z'⁻¹ * b⁻¹ := by group
    _ = a * (b * z) * z' * z⁻¹ * a⁻¹ * z'⁻¹ * b⁻¹ := by rw [h1]
    _ = a * b * (z * z') * z⁻¹ * a⁻¹ * z'⁻¹ * b⁻¹ := by group
    _ = a * b * (z' * z) * z⁻¹ * a⁻¹ * z'⁻¹ * b⁻¹ := by rw [h2]
    _ = a * b * (z' * a⁻¹) * z'⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * z') * z'⁻¹ * b⁻¹ := by rw [h3]
    _ = a * b * a⁻¹ * b⁻¹ := by group

theorem wp1_xz_sq {x z : G} (hx : x * x = 1) (hz : z * z = 1) (hxz : x * z = z * x) :
    (x * z) ^ 2 = 1 := by
  have hc : Commute x z := hxz
  rw [hc.mul_pow, sq x, sq z, hx, hz, one_mul]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_mul_mul_of_commute {z₁ z₂ a b : G} (h1a : Commute z₁ a) (h1b : Commute z₁ b)
    (h2a : Commute z₂ a) (h2b : Commute z₂ b) (h12 : Commute z₁ z₂) :
    z₁ * a * (z₂ * b) * (z₁ * a)⁻¹ * (z₂ * b)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have c1 : Commute z₁ (a * z₂ * b * a⁻¹) :=
    ((h1a.mul_right h12).mul_right h1b).mul_right h1a.inv_right
  have c2 : Commute z₂ (b * a⁻¹ * b⁻¹) := (h2b.mul_right h2a.inv_right).mul_right h2b.inv_right
  calc z₁ * a * (z₂ * b) * (z₁ * a)⁻¹ * (z₂ * b)⁻¹
      = z₁ * (a * z₂ * b * a⁻¹) * z₁⁻¹ * b⁻¹ * z₂⁻¹ := by group
    _ = a * (z₂ * (b * a⁻¹ * b⁻¹) * z₂⁻¹) := by rw [c1.eq, mul_inv_cancel_right]; group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [c2.eq, mul_inv_cancel_right]; group

omit [Finite G] in
theorem conj_cancel (g x : G) : g * (g⁻¹ * x * g) * g⁻¹ = x := by group

omit [Finite G] in
theorem conj_cancel_left (g x : G) : g⁻¹ * (g * x * g⁻¹) * g = x := by group

omit [Finite G] in
theorem mul_zpow_conj {z b : G} (hzz : z * z = 1) (hbb : b * b = 1)
    (m : ℤ) : z * (z * b) ^ m = (z * b) ^ (-m) * z := by
  have hzinv : z⁻¹ = z := inv_eq_of_mul_eq_one_right hzz
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hbb
  have hzx : z * (z * b) * z⁻¹ = (z * b)⁻¹ := by
    rw [hzinv, mul_inv_rev, hbinv, hzinv, ← mul_assoc, hzz, one_mul]
  have h1 : z * (z * b) ^ m * z⁻¹ = ((z * b)⁻¹) ^ m := by
    rw [← hzx]
    exact (map_zpow (MulAut.conj z) (z * b) m)
  rw [zpow_neg, ← inv_zpow, ← h1]
  group

omit [Finite G] in
theorem sq_eq_inv {a : G} (h : a ^ 3 = 1) : a ^ 2 = a⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact h)

omit [Finite G] in
theorem stepA_eq_one_of_sq_cube {x : G} (h2 : x ^ 2 = 1) (h3 : x ^ 3 = 1) : x = 1 := by
  calc x = x ^ 3 * (x ^ 2)⁻¹ := by group
    _ = 1 := by rw [h2, h3, inv_one, mul_one]

omit [Finite G] in
theorem thg_conj_centralizer {g d y : G} (hgd : g * d = d * g) (hy : y * d = d * y) :
    g * y * g⁻¹ * d = d * (g * y * g⁻¹) := by
  have h1 : g⁻¹ * d = d * g⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hgd]
    group
  calc g * y * g⁻¹ * d = g * y * (g⁻¹ * d) := by group
    _ = g * y * (d * g⁻¹) := by rw [h1]
    _ = g * (y * d) * g⁻¹ := by group
    _ = g * (d * y) * g⁻¹ := by rw [hy]
    _ = (g * d) * y * g⁻¹ := by group
    _ = (d * g) * y * g⁻¹ := by rw [hgd]
    _ = d * (g * y * g⁻¹) := by group

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {z : G}

end

section

open Subgroup
variable {G : Type} [Group G] {w : G}

theorem conj_inv' (w p : G) : w * p⁻¹ * w⁻¹ = (w * p * w⁻¹)⁻¹ := by group

end

section

open Subgroup
variable {H : Type*} [Group H] [Finite H]

omit [Finite H] in
theorem pow_two_sq_of_pow_three {x : H} (hx3 : x ^ 3 = 1) : (x ^ 2) ^ 2 = x := by
  rw [← pow_mul]
  conv_rhs => rw [← mul_one x, ← hx3]
  group

end

section

open Subgroup
variable {K : Type*} [Group K]

theorem pow_eq_pow_mod_two {x : K} (hx : x * x = 1) (n : ℕ) : x ^ n = x ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, sq, hx, one_pow, one_mul]

end

section

open Subgroup
variable {P : Type*} [Group P] {ι : P} (hιι : ι * ι = 1)

include hιι in
theorem inv_eq_of_sq : ι⁻¹ = ι := inv_eq_of_mul_eq_one_right hιι

end

section

open Subgroup
variable {Q : Type*} [Group Q] {ρ : Q} {σ : Q}

theorem dihPow_comm_w (hσ : σ * σ = 1) (hc : σ * ρ * σ⁻¹ = ρ⁻¹) (k : ℕ) :
    ρ ^ k * σ = σ * (ρ ^ k)⁻¹ := by
  have hσi : σ⁻¹ = σ := inv_eq_of_mul_eq_one_right hσ
  have h1 : σ * ρ ^ k * σ = (ρ ^ k)⁻¹ := by
    have := map_pow (MulAut.conj σ) ρ k
    simp only [MulAut.conj_apply, hc, inv_pow] at this
    rwa [hσi] at this
  calc ρ ^ k * σ = (σ * σ) * ρ ^ k * σ := by rw [hσ, one_mul]
    _ = σ * (σ * ρ ^ k * σ) := by group
    _ = σ * (ρ ^ k)⁻¹ := by rw [h1]

end

section

open Subgroup
variable {U : Type*} [Group U]

theorem conj_zpow_eq_zpow_mul {y r : U} {j : ℤ} (h : r⁻¹ * y * r = y ^ j) (i : ℤ) :
    r⁻¹ * y ^ i * r = y ^ (j * i) := by
  have := conj_zpow (i := i) (a := r⁻¹) (b := y)
  rw [inv_inv] at this
  rw [← this, h, ← zpow_mul]

end

section

open Subgroup
variable {X : Type} [Group X]

theorem inv_fix {g y : X} (h : g * y * g⁻¹ = y) : g⁻¹ * y * g = y := by
  calc g⁻¹ * y * g = g⁻¹ * (g * y * g⁻¹) * g := by rw [h]
    _ = y := by group

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem zpow_mul_self_eq_one {u : X} (hu : u * u = 1) (k : ℤ) : u ^ k * u ^ k = 1 := by
  rw [← zpow_add, ← two_mul, zpow_mul]
  have : u ^ (2 : ℤ) = 1 := by rw [zpow_two, hu]
  rw [this, one_zpow]

end

section

open Subgroup
variable {Y : Type*} [Group Y]

theorem conj_zpow_mul_pair {s s' : Y} (hs : s * s = 1) (hs' : s' * s' = 1) (j : ℤ) :
    s * (s * s') ^ j * s⁻¹ = ((s * s') ^ j)⁻¹ := by
  have h1 : s * (s * s') * s⁻¹ = (s * s')⁻¹ := by
    have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
    have hs'i : s'⁻¹ = s' := inv_eq_of_mul_eq_one_right hs'
    rw [mul_inv_rev, hsi, hs'i, ← mul_assoc, hs, one_mul]
  have h2 : (MulAut.conj s) ((s * s') ^ j) = ((MulAut.conj s) (s * s')) ^ j := map_zpow _ _ _
  simp only [MulAut.conj_apply] at h2
  rw [h2, h1, inv_zpow]

end

section

open Subgroup Equiv Perm
variable {G : Type} [Group G]

end

section

open scoped BigOperators Classical
variable {S : Type*} [Group S]

theorem dihedral_t_pow {r s : S} (hs : s * s = 1) (hrel : s * r * s = r⁻¹) (n : ℕ) :
    s * r ^ n * s = (r ^ n)⁻¹ := by
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have h := conj_pow (a := s) (b := r) (i := n)
  rw [hsinv, hrel, inv_pow] at h
  exact h.symm

end

section

open scoped IsMulCommutative
variable {G : Type} [Group G]

theorem pow_mod_two {x : G} (hx : x ^ 2 = 1) (k : ℕ) : x ^ k = x ^ (k % 2) := by
  conv_lhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul, hx, one_pow, mul_one]

end

section

open scoped IsMulCommutative
variable {K : Type} [Group K]

end

section

open scoped Pointwise
variable {G : Type*} [Group G]

theorem invol_conj_invol {t : G} (ht : t * t = 1) (a : G) : t * (t * a * t) * t = a := by
  rw [show t * (t * a * t) * t = (t * t) * a * (t * t) by group, ht]
  group

theorem mul_pow_mul_eq_inv {a b : G} (ha : a * a = 1) (hb : b * b = 1) (k : ℕ) :
    a * (a * b) ^ k * a = ((a * b) ^ k)⁻¹ := by
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hara : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    rw [hainv, mul_inv_rev, hainv, hbinv, ← mul_assoc, ha, one_mul]
  calc a * (a * b) ^ k * a = a * (a * b) ^ k * a⁻¹ := by rw [hainv]
    _ = (a * (a * b) * a⁻¹) ^ k := conj_pow.symm
    _ = ((a * b) ^ k)⁻¹ := by rw [hara, inv_pow]

end

section

open scoped Pointwise
variable {G : Type*} [Group G] {α : G}

theorem sqA_inv (hα : α * α = 1) {q : G} (hq : q = 1 ∨ q = α) : q⁻¹ = 1 ∨ q⁻¹ = α := by
  rcases hq with h1 | h1 <;> rw [h1]
  · left; simp
  · right; exact inv_eq_of_mul_eq_one_right hα

end

section

open scoped Pointwise
variable {G : Type*} [Group G] {α : G} {t : G}

theorem sqA_sqB_false (ht1 : t ≠ 1) (hαt : α ≠ t) (hαt1 : α * t ≠ 1) (hαta : α * t ≠ α) {q : G}
    (hA : q = 1 ∨ q = α) (hB : q = t ∨ q = α * t) : False := by
  rcases hA with h1 | h1 <;> rcases hB with h2 | h2
  · exact ht1 (h2.symm.trans h1)
  · exact hαt1 (h2.symm.trans h1)
  · exact hαt (h1.symm.trans h2)
  · exact hαta (h2.symm.trans h1)

theorem sqB_mul_sqB (hα : α * α = 1) (ht : t * t = 1) (hc : α * t = t * α) {q q' : G}
    (hq : q = t ∨ q = α * t) (hq' : q' = t ∨ q' = α * t) : q * q' = 1 ∨ q * q' = α := by
  rcases hq with h1 | h1 <;> rcases hq' with h2 | h2 <;> rw [h1, h2]
  · left; exact ht
  · right
    calc t * (α * t) = (t * α) * t := by group
      _ = (α * t) * t := by rw [← hc]
      _ = α * (t * t) := by group
      _ = α := by rw [ht, mul_one]
  · right
    calc α * t * t = α * (t * t) := by group
      _ = α := by rw [ht, mul_one]
  · left
    calc α * t * (α * t) = α * (t * α) * t := by group
      _ = α * (α * t) * t := by rw [← hc]
      _ = (α * α) * (t * t) := by group
      _ = 1 := by rw [hα, ht, mul_one]

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem comm_mul_t (x x' y : G) :
    x * x' * y * (x * x')⁻¹ * y⁻¹ =
      x * (x' * y * x'⁻¹ * y⁻¹) * x⁻¹ * (x * y * x⁻¹ * y⁻¹) := by group

theorem comm_of_mul_self_eq_one {b x : G} (hb : b * b = 1) (hx : x * x = 1)
    (h : (b * x) * (b * x) = 1) : b * x = x * b := by
  have h1 := inv_eq_of_mul_eq_one_right h
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hb, inv_eq_of_mul_eq_one_right hx] at h1
  exact h1.symm

theorem fc_conj_ne_one {x c : G} (hx : x ≠ 1) : c * x * c⁻¹ ≠ 1 := by
  intro h
  apply hx
  calc x = c⁻¹ * (c * x * c⁻¹) * c := by group
    _ = 1 := by rw [h]; group

theorem mul_self_of_commute {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (h : x * y = y * x) : x * y * (x * y) = 1 := by
  calc x * y * (x * y) = x * (y * x) * y := by simp only [mul_assoc]
    _ = x * (x * y) * y := by rw [← h]
    _ = 1 := by rw [← mul_assoc, hx, one_mul, hy]

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_of_form {x y : G} (h : x⁻¹ * y⁻¹ * x * y = 1) : x * y = y * x := by
  calc x * y = y * x * (x⁻¹ * y⁻¹ * x * y) := by group
    _ = y * x := by rw [h, mul_one]

omit [Finite G] in
theorem conj_mul4 (g p q r t : G) :
    g * (p * q * r * t) * g⁻¹ = (g * p * g⁻¹) * (g * q * g⁻¹) * (g * r * g⁻¹) * (g * t * g⁻¹) := by
  group

omit [Finite G] in
theorem inv_comm_of_comm {r x : G} (h : r * x = x * r) : r⁻¹ * x = x * r⁻¹ := by
  calc r⁻¹ * x = r⁻¹ * (x * r) * r⁻¹ := by group
    _ = r⁻¹ * (r * x) * r⁻¹ := by rw [h]
    _ = x * r⁻¹ := by group

end

section

open scoped commutatorElement
variable {A : Type} [Group A] [Finite A]

omit [Finite A] in
theorem comm_of_conj_eq_inv {g x : A} (h : x * g = g * x) : g * x * g⁻¹ = x := by
  rw [← h, mul_inv_cancel_right]

end

section

open scoped commutatorElement
variable {D : Type*} [Group D]

theorem conj_eq_of_comm {y c : D} (h : y * c = c * y) : y * c * y⁻¹ = c := by
  rw [h]; group

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

set_option linter.unusedSectionVars false in
theorem conj_mul_of_sq {a x y : G} (haa : a * a = 1) : a * (x * y) * a = (a * x * a) * (a * y * a) := by
  calc a * (x * y) * a = a * x * (a * a) * y * a := by rw [haa]; group
    _ = (a * x * a) * (a * y * a) := by group

theorem inv_conj_of_conj {g x y : G} (h : g * x * g⁻¹ = y) : g⁻¹ * y * g = x := by
  rw [← h]; group

theorem vtri_cube_swap {x y : G} (hx : x * x = 1) (hy : y * y = 1) (h : (x * y) ^ 3 = 1) :
    (y * x) ^ 3 = 1 := by
  have e : y * x = (x * y)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hx, inv_eq_of_mul_eq_one_right hy]
  rw [e, inv_pow, h, inv_one]

theorem zero_of_add {M : Type*} [AddCommGroup M] (x : M → G)
    (hadd : ∀ c d, x (c + d) = x c * x d) : x 0 = 1 := by
  simpa using hadd 0 0

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] [HasDistribNeg G]

omit [HasDistribNeg G] in
theorem aux_conj_mul (u x y : G) : u * (x * y) * u⁻¹ = (u * x * u⁻¹) * (u * y * u⁻¹) := by group

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] {x : G} {y : G}

theorem l3b_pow_mul_eq (hyx : y⁻¹ * x * y = x⁻¹) (k : ℕ) : x ^ k * y = y * x ^ (-(k : ℤ)) := by
  have h : y⁻¹ * x ^ k * y = (x ^ k)⁻¹ := by
    have := map_pow (MulAut.conj y⁻¹) x k
    simp only [MulAut.conj_apply, inv_inv] at this
    rw [this, hyx, inv_pow]
  calc x ^ k * y = y * (y⁻¹ * x ^ k * y) := by group
    _ = y * x ^ (-(k : ℤ)) := by rw [h, zpow_neg, zpow_natCast]

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem commutator_mul_eq {a a' d d' : G} (haa' : a * a' = a' * a) (had : a * d = d * a)
    (had' : a * d' = d' * a) (ha'd : a' * d = d * a') (ha'd' : a' * d' = d' * a') :
    (a * d) * (a' * d') * (a * d)⁻¹ * (a' * d')⁻¹ = d * d' * d⁻¹ * d'⁻¹ := by
  have c1 : Commute a d := had
  have c2 : Commute a a' := haa'
  have c3 : Commute a d' := had'
  have c4 : Commute a' d := ha'd
  have c5 : Commute a' d' := ha'd'
  have h1 : Commute a (d * a' * d' * d⁻¹) :=
    ((c1.mul_right c2).mul_right c3).mul_right c1.inv_right
  have h2 : Commute a' (d' * d⁻¹ * d'⁻¹) := (c5.mul_right c4.inv_right).mul_right c5.inv_right
  calc (a * d) * (a' * d') * (a * d)⁻¹ * (a' * d')⁻¹
      = a * (d * a' * d' * d⁻¹) * a⁻¹ * d'⁻¹ * a'⁻¹ := by group
    _ = (d * a' * d' * d⁻¹) * d'⁻¹ * a'⁻¹ := by rw [h1.mul_inv_cancel]
    _ = d * (a' * (d' * d⁻¹ * d'⁻¹) * a'⁻¹) := by group
    _ = d * (d' * d⁻¹ * d'⁻¹) := by rw [h2.mul_inv_cancel]
    _ = d * d' * d⁻¹ * d'⁻¹ := by group

theorem conj_pow_eq_mul_pow {w c d : G} (hwc : w * c * w⁻¹ = c * d) (hwd : w * d * w⁻¹ = d)
    (k : ℕ) : w ^ k * c * (w ^ k)⁻¹ = c * d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwdk : w * d ^ k * w⁻¹ = d ^ k := by rw [← conj_pow, hwd]
    calc w ^ (k + 1) * c * (w ^ (k + 1))⁻¹ = w * (w ^ k * c * (w ^ k)⁻¹) * w⁻¹ := by group
      _ = w * c * w⁻¹ * (w * d ^ k * w⁻¹) := by rw [ih]; group
      _ = c * d ^ (k + 1) := by rw [hwc, hwdk, pow_succ']; group

theorem conj_pow_eq_of_conj_eq {b c : G} (h : b * c * b⁻¹ = c) (m : ℕ) : b ^ m * c * (b ^ m)⁻¹ = c := by
  have hc : Commute b c := mul_inv_eq_iff_eq_mul.mp h
  exact (Commute.pow_left hc m).mul_inv_cancel

theorem eq_one_of_cube_of_sq {g : G} (h3 : g ^ 3 = 1) (h2 : g ^ 2 = 1) : g = 1 := by
  rw [pow_succ, h2, one_mul] at h3
  exact h3

set_option linter.unusedSectionVars false in
theorem late_klein_trich {z t : G} (hz2 : z * z = 1) (ht2 : t * t = 1) (hzt : z * t = t * z)
    {a ε₁ ε₂ : G} (ha : a = z ∨ a = t ∨ a = z * t)
    (h₁ : ε₁ = 1 ∨ ε₁ = z ∨ ε₁ = t ∨ ε₁ = z * t) (h₂ : ε₂ = 1 ∨ ε₂ = z ∨ ε₂ = t ∨ ε₂ = z * t)
    (h₂1 : ε₂ ≠ 1) (h₂a : ε₂ ≠ a) (h₁1 : ε₁ ≠ 1) (h₁a : ε₁ ≠ a) :
    ε₁ = ε₂ ∨ ε₁ = ε₂ * a := by
  have hzzt : z * (z * t) = t := by rw [← mul_assoc, hz2, one_mul]
  have htzt : t * (z * t) = z := by rw [hzt, ← mul_assoc, ht2, one_mul]
  have hztz : (z * t) * z = t := by rw [hzt, mul_assoc, hz2, mul_one]
  have hztt : (z * t) * t = z := by rw [mul_assoc, ht2, mul_one]
  rcases ha with ha | ha | ha <;> rcases h₁ with h₁ | h₁ | h₁ | h₁ <;>
    rcases h₂ with h₂ | h₂ | h₂ | h₂ <;> subst ha h₁ h₂ <;>
    first
    | exact absurd rfl h₂1
    | exact absurd rfl h₁1
    | exact absurd rfl h₂a
    | exact absurd rfl h₁a
    | exact Or.inl rfl
    | exact Or.inr rfl
    | exact Or.inr hzt
    | exact Or.inr hztz.symm
    | exact Or.inr hztt.symm
    | exact Or.inr hzzt.symm
    | exact Or.inr htzt.symm

theorem sq_mul_of_comm {u f : G} (hu : u * u = 1) (hc : u * f = f * u) :
    (u * f) * (u * f) = f * f := by
  calc (u * f) * (u * f) = u * (f * u) * f := by group
    _ = u * (u * f) * f := by rw [hc]
    _ = (u * u) * (f * f) := by group
    _ = f * f := by rw [hu, one_mul]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_mul_eq (x a b : G) :
    x * (a * b) * x⁻¹ * (a * b)⁻¹ = (x * a * x⁻¹ * a⁻¹) * (a * (x * b * x⁻¹ * b⁻¹) * a⁻¹) := by
  group

omit [Finite G] in
theorem commutator_mul_mul_eq {a b e f : G} (heb : e * b = b * e) (hfa : f * a = a * f)
    (hef : e * f = f * e) : a * e * (b * f) * (a * e)⁻¹ * (b * f)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have hfa' : f * a⁻¹ = a⁻¹ * f := (Commute.inv_right (show Commute f a from hfa)).eq
  calc a * e * (b * f) * (a * e)⁻¹ * (b * f)⁻¹
      = a * (e * b) * f * e⁻¹ * a⁻¹ * f⁻¹ * b⁻¹ := by group
    _ = a * (b * e) * f * e⁻¹ * a⁻¹ * f⁻¹ * b⁻¹ := by rw [heb]
    _ = a * b * (e * f) * e⁻¹ * a⁻¹ * f⁻¹ * b⁻¹ := by group
    _ = a * b * (f * e) * e⁻¹ * a⁻¹ * f⁻¹ * b⁻¹ := by rw [hef]
    _ = a * b * (f * a⁻¹) * f⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * f) * f⁻¹ * b⁻¹ := by rw [hfa']
    _ = a * b * a⁻¹ * b⁻¹ := by group

omit [Finite G] in
theorem conj_of_comm {f t : G} (h : f * t = t * f) : f * t * f⁻¹ = t := by
  rw [h]; group

omit [Finite G] in
theorem sq_eq_one_of_inv_comm {y x : G} (hinv : y * x * y⁻¹ = x⁻¹) (hc : x * y = y * x) :
    x ^ 2 = 1 := by
  have h : y * x * y⁻¹ = x := by rw [← hc]; group
  rw [h] at hinv
  rw [pow_two]
  exact mul_eq_one_iff_eq_inv.2 hinv

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {s : G}

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {t' : G} (ht2 : t' * t' = 1)

set_option linter.unusedSectionVars false in
include ht2 in
theorem tconj_mul (x y : G) : t' * (x * y) * t' = (t' * x * t') * (t' * y * t') := by
  calc t' * (x * y) * t' = t' * x * (t' * t') * y * t' := by rw [ht2]; group
    _ = (t' * x * t') * (t' * y * t') := by group

set_option linter.unusedSectionVars false in
include ht2 in
theorem tconj_tconj (x : G) : t' * (t' * x * t') * t' = x := by
  calc t' * (t' * x * t') * t' = (t' * t') * x * (t' * t') := by group
    _ = x := by rw [ht2]; group

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {u : G} {v : G}

theorem dih_left (huu : u * u = 1) (hvv : v * v = 1) : u * (u * v) * u⁻¹ = (u * v)⁻¹ := by
  have hu : u⁻¹ = u := inv_eq_of_mul_eq_one_right huu
  have hv : v⁻¹ = v := inv_eq_of_mul_eq_one_right hvv
  rw [mul_inv_rev, hu, hv]
  calc u * (u * v) * u = (u * u) * v * u := by group
    _ = v * u := by rw [huu, one_mul]

theorem dih_right (huu : u * u = 1) (hvv : v * v = 1) : v * (u * v) * v⁻¹ = (u * v)⁻¹ := by
  have hu : u⁻¹ = u := inv_eq_of_mul_eq_one_right huu
  have hv : v⁻¹ = v := inv_eq_of_mul_eq_one_right hvv
  rw [mul_inv_rev, hu, hv]
  calc v * (u * v) * v = v * u * (v * v) := by group
    _ = v * u := by rw [hvv, mul_one]

end

section

open scoped commutatorElement
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
theorem mul_comm_of_conj_eq {c y : H} (h : c * y * c⁻¹ = y) : y * c = c * y :=
  (mul_inv_eq_iff_eq_mul.mp h).symm

end

section

open scoped commutatorElement
variable {K : Type} [Group K] [Finite K]

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

theorem commute_conj_conj {x y : X} (g : X) (h : Commute x y) :
    Commute (g * x * g⁻¹) (g * y * g⁻¹) := by
  change _ * _ = _ * _
  calc g * x * g⁻¹ * (g * y * g⁻¹) = g * (x * y) * g⁻¹ := by group
    _ = g * (y * x) * g⁻¹ := by rw [h.eq]
    _ = g * y * g⁻¹ * (g * x * g⁻¹) := by group

end

section

open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

theorem conj_conj_of_sq {t : G} (ht : t * t = 1) (v : G) : t * (t * v * t⁻¹) * t⁻¹ = v := by
  have : t * (t * v * t⁻¹) * t⁻¹ = (t * t) * v * (t * t)⁻¹ := by group
  rw [this, ht]
  group

end

section

open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

theorem conj_zpow_eq_inv {t x : G} (h : t * x * t⁻¹ = x⁻¹) (i : ℤ) :
    t * x ^ i * t⁻¹ = (x ^ i)⁻¹ := by
  rw [← conj_zpow, h, inv_zpow]

theorem eq_one_of_conj_inv_eq_one {g x : G} (h : g⁻¹ * x * g = 1) : x = 1 := by
  have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
  rw [e, h]; group

end

section

open scoped commutatorElement Pointwise
variable {X : Type} [Group X] {z' : X}

theorem mem_pair_sq (hz2 : z' * z' = 1) {a : X} (ha : a = 1 ∨ a = z') : a * a = 1 := by
  rcases ha with rfl | rfl
  · simp
  · exact hz2

end

section

variable {A : Type} [Group A]

theorem ksm_ne_inv_of_three {a : A} (h3 : a ^ 3 = 1) (ha : a ≠ 1) : a ≠ a⁻¹ := by
  intro h
  apply ha
  have hsq : a * a = 1 := by
    have h' : a * a⁻¹ = 1 := mul_inv_cancel a
    rwa [← h] at h'
  have h3a : a ^ 3 = a := by rw [pow_three, hsq, mul_one]
  exact h3a.symm.trans h3

end

section

variable {E : Type*} [Group E]

theorem cube_swap {s t : E} (h : (s * t) ^ 3 = 1) : (t * s) ^ 3 = 1 := by
  have e : t * s = s⁻¹ * (s * t) * s⁻¹⁻¹ := by group
  rw [e, conj_pow, h]; group

end

section

variable {G : Type*} [Group G]

theorem comm_of_rel_eval {y e : G} (he : e * e = 1) (h : y * e * y⁻¹ * e = 1) : e * y = y * e := by
  have h1 : y * e * y⁻¹ = e := by
    have := eq_inv_of_mul_eq_one_left h
    rw [this, inv_eq_of_mul_eq_one_right he]
  calc e * y = (y * e * y⁻¹) * y := by rw [h1]
    _ = y * e := by group

theorem commute_of_conj_eq {g a : G} (h : g * a * g⁻¹ = a) : g * a = a * g := by
  calc g * a = g * a * g⁻¹ * g := by group
    _ = a * g := by rw [h]

theorem conj_eq_of_fixed_inputs2311v {x y u : G} (h : (x⁻¹ * y) * u * (x⁻¹ * y)⁻¹ = u) :
    y * u * y⁻¹ = x * u * x⁻¹ := by
  have : y * u * y⁻¹ = x * ((x⁻¹ * y) * u * (x⁻¹ * y)⁻¹) * x⁻¹ := by group
  rw [this, h]

theorem conj_pow_of_inv {q s : G} (hq : q * q = 1) (hqs : q * s * q = s⁻¹) (n : ℕ) :
    q * s ^ n * q = (s ^ n)⁻¹ := by
  have hqi : q⁻¹ = q := inv_eq_of_mul_eq_one_right hq
  have h := conj_pow (i := n) (a := q) (b := s)
  rw [hqi, hqs, inv_pow] at h
  exact h.symm

theorem conj_zpow_invol {s t : G} (hs : s * s = 1) (ht : t * t = 1) (k : ℤ) :
    s * (s * t) ^ k * s = (s * t) ^ (-k) := by
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hsy : s * (s * t) * s⁻¹ = (s * t)⁻¹ := by
    rw [mul_inv_rev, hsi, hti, ← mul_assoc, hs, one_mul]
  have := conj_zpow (a := s) (b := s * t) (i := k)
  rw [hsy, inv_zpow', hsi] at this
  exact this.symm

set_option linter.unusedSectionVars false in
theorem exists_pow_eq_zpow {g : G} (hg : g ^ 3 = 1) (m : ℤ) :
    ∃ k : ℕ, k < 3 ∧ g ^ m = g ^ k := by
  have hg' : g ^ (3 : ℤ) = 1 := by exact_mod_cast hg
  have h0 : 0 ≤ m % 3 := Int.emod_nonneg m (by decide)
  refine ⟨(m % 3).toNat, by omega, ?_⟩
  rw [zpow_eq_zpow_emod m hg', ← zpow_natCast, Int.toNat_of_nonneg h0]

theorem graphType_commute_of_conj_eq (A B W : G) (h : A * W * A⁻¹ = B * W * B⁻¹) :
    A⁻¹ * B * W = W * (A⁻¹ * B) := by
  calc A⁻¹ * B * W = A⁻¹ * (B * W * B⁻¹) * B := by group
    _ = A⁻¹ * (A * W * A⁻¹) * B := by rw [h]
    _ = W * (A⁻¹ * B) := by group

theorem graphType_twisted_fixed (P a b c x : G) (hx : x = a⁻¹ * (P * b * P⁻¹))
    (hF : b⁻¹ * (P * c * P⁻¹) = x) : P * (b * c⁻¹) * P⁻¹ = a * b⁻¹ := by
  have h1 : P * c * P⁻¹ = b * (a⁻¹ * (P * b * P⁻¹)) := by
    rw [← hx, ← hF]; group
  calc P * (b * c⁻¹) * P⁻¹ = (P * b * P⁻¹) * (P * c * P⁻¹)⁻¹ := by group
    _ = (P * b * P⁻¹) * (b * (a⁻¹ * (P * b * P⁻¹)))⁻¹ := by rw [h1]
    _ = a * b⁻¹ := by group

theorem iii_comm_of_conj {c y : G} (h : c⁻¹ * y * c = y) : c * y = y * c := by
  calc c * y = c * (c⁻¹ * y * c) := by rw [h]
    _ = y * c := by group

theorem mul_pow_eq {s t : G} (hs : s * s = 1) (ht : t * t = 1) (j : ℕ) :
    s * (s * t) ^ j = ((s * t) ^ j)⁻¹ * s := by
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_left hs
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_left ht
  have hsemi : SemiconjBy s (s * t) (s * t)⁻¹ := by
    change s * (s * t) = (s * t)⁻¹ * s
    rw [mul_inv_rev, htinv, hsinv, ← mul_assoc, hs, one_mul, mul_assoc, hs, mul_one]
  have hpow := hsemi.pow_right j
  rw [inv_pow] at hpow
  exact hpow.eq

theorem phi4B_tau_mul {e : G} (he : e * e = 1) (a b : G) :
    e * a * e * (e * b * e) = e * (a * b) * e := by
  have hee : ∀ t : G, e * (e * t) = t := fun t => by rw [← mul_assoc, he, one_mul]
  simp only [mul_assoc, hee]

theorem pow_mod_five {g : G} (h : g ^ 5 = 1) (n : ℕ) : g ^ n = g ^ (n % 5) := by
  conv_lhs => rw [← Nat.div_add_mod n 5, pow_add, pow_mul, h, one_pow, one_mul]

theorem vtri_comm_of_sq {x y : G} (hx : x * x = 1) (hy : y * y = 1) (h : (x * y) ^ 2 = 1) :
    x * y = y * x := by
  have e : x * y * (x * y) = 1 := by rw [← pow_two]; exact h
  have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
  have hyi : y⁻¹ = y := inv_eq_of_mul_eq_one_right hy
  have := eq_inv_of_mul_eq_one_left e
  rw [mul_inv_rev, hxi, hyi] at this
  exact this

end

section

variable {G : Type*} [Group G] (p : G) (g : G)

theorem exists_tree_w (nf : ℕ) (T : ℕ → Prop) (p c : ℕ → ℕ) (g : ℕ → G)
    (hpc : ∀ i < nf, T i → p i < c i)
    (hinj : ∀ i < nf, ∀ i' < nf, T i → T i' → c i = c i' → i = i') :
    ∃ wv : ℕ → G, wv 0 = 1 ∧ ∀ i < nf, T i → wv (c i) = wv (p i) * g i := by
  classical
  have key : ∀ B, ∃ wv : ℕ → G, wv 0 = 1 ∧
      ∀ i < nf, T i → c i < B → wv (c i) = wv (p i) * g i := by
    intro B
    induction B with
    | zero => exact ⟨fun _ => 1, rfl, fun i _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ B ih =>
      obtain ⟨wv, hw0, hw⟩ := ih
      refine ⟨fun D => if D = B then
          (if hB : ∃ i, i < nf ∧ T i ∧ c i = B then wv (p hB.choose) * g hB.choose else wv B)
        else wv D, ?_, ?_⟩
      · dsimp only
        by_cases h0 : (0 : ℕ) = B
        · have hn : ¬∃ i, i < nf ∧ T i ∧ c i = B := fun ⟨i, hi, hT, hc⟩ => by
            have := hpc i hi hT
            omega
          rw [ite_eq_left h0, dite_eq_right hn, ← h0, hw0]
        · rw [ite_eq_right h0, hw0]
      · intro i hi hTi hci
        dsimp only
        have hpB : p i ≠ B := by
          have := hpc i hi hTi
          omega
        rw [ite_eq_right hpB]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hci with hlt | heq
        · rw [ite_eq_right (by omega : c i ≠ B)]
          exact hw i hi hTi hlt
        · have hB : ∃ i, i < nf ∧ T i ∧ c i = B := ⟨i, hi, hTi, heq⟩
          rw [ite_eq_left heq, dite_eq_left hB]
          have hs := hB.choose_spec
          rw [hinj _ hs.1 _ hi hs.2.1 hTi (hs.2.2.trans heq.symm)]
  obtain ⟨wv, hw0, hw⟩ := key ((Finset.range nf).sup c + 1)
  exact ⟨wv, hw0, fun i hi hTi =>
    hw i hi hTi (Nat.lt_succ_of_le (Finset.le_sup (f := c) (Finset.mem_range.2 hi)))⟩

end

section

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem conj_eq_of_mul_eq {w g t : G} (h : w * g = t * w) : w * g * w⁻¹ = t := by
  rw [h]; group

omit [Finite G] in
theorem conj_eq_one {g x : G} (h : g⁻¹ * x * g = 1) : x = 1 := by
  calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    _ = 1 := by rw [h]; group

end

section

variable {G : Type*} [Group G] {a : G} {b : G}

theorem klein_h2 (hb : b * b = 1) (hab : a * b = b * a) : b * (a * b) = a := by
  rw [hab, ← mul_assoc, hb, one_mul]

theorem mul_mul_eq_of_comm (ha : a * a = 1) (hab : a * b = b * a) : a * b * a = b := by
  rw [hab, mul_assoc, ha, mul_one]

end

section

variable {G : Type*} [Group G] {c : G} {t : G}

end

section

variable {G : Type*} [Group G] {s : G} {t : G}

theorem pair_conj (hs : s * s = 1) (ht : t * t = 1) : s * (s * t) * s = (s * t)⁻¹ := by
  have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  rw [mul_inv_rev, hs', ht']
  calc s * (s * t) * s = (s * s) * t * s := by simp only [mul_assoc]
    _ = t * s := by rw [hs, one_mul]

end

section

variable {G : Type*} [Group G] {t : G}

theorem inv_eq_mul_self (ht : t ^ 3 = 1) : t⁻¹ = t * t := by
  rw [inv_eq_iff_mul_eq_one, ← pow_three]
  exact ht

end

section

variable {G : Type*} [Group G] {v : G} {s : G}

end

section

variable {G : Type} [Group G]

theorem burnsideJ49B_eq_one_of_sq {x : G} (h5 : x ^ 5 = 1) (h2 : x * x = 1) : x = 1 := by
  have h2' : x ^ 2 = 1 := by rw [pow_two]; exact h2
  have := (pow_gcd_eq_one (a := x)).mpr ⟨h2', h5⟩
  rwa [show Nat.gcd 2 5 = 1 by norm_num, pow_one] at this

theorem comm_conj_iff (a x y : G) :
    a * x * a⁻¹ * (a * y * a⁻¹) = a * y * a⁻¹ * (a * x * a⁻¹) ↔ x * y = y * x := by
  rw [show a * x * a⁻¹ * (a * y * a⁻¹) = a * (x * y) * a⁻¹ by group,
    show a * y * a⁻¹ * (a * x * a⁻¹) = a * (y * x) * a⁻¹ by group]
  constructor
  · intro e
    exact mul_left_cancel (mul_right_cancel e)
  · intro e
    rw [e]

theorem comm_inv {g u : G} (h : g * u = u * g) : g * u⁻¹ = u⁻¹ * g :=
  (Commute.inv_right (show Commute g u from h)).eq

theorem conj_comm_iff_TwoGame (y g x : G) :
    g * (y * x * y⁻¹) = (y * x * y⁻¹) * g ↔ (y⁻¹ * g * y) * x = x * (y⁻¹ * g * y) := by
  obtain ⟨c, rfl⟩ : ∃ c, g = y * c * y⁻¹ := ⟨y⁻¹ * g * y, by group⟩
  have e1 : y⁻¹ * (y * c * y⁻¹) * y = c := by group
  have e2 : y * c * y⁻¹ * (y * x * y⁻¹) = y * (c * x) * y⁻¹ := by group
  have e3 : y * x * y⁻¹ * (y * c * y⁻¹) = y * (x * c) * y⁻¹ := by group
  rw [e1, e2, e3]
  constructor
  · intro hh
    exact mul_left_cancel (mul_right_cancel hh)
  · intro hh
    rw [hh]

theorem conj_mul_of_comm {a z t : G} (h : z * t = t * z) : a * z * t * (a * z)⁻¹ = a * t * a⁻¹ := by
  calc a * z * t * (a * z)⁻¹ = a * (z * t * z⁻¹) * a⁻¹ := by group
    _ = a * t * a⁻¹ := by rw [h]; group

theorem conj_sq (g x : G) : (g⁻¹ * x * g) ^ 2 = g⁻¹ * x ^ 2 * g := by
  simp only [pow_two]; group

theorem eq_one_of_mul_self_of_pow_three {x : G} (h2 : x * x = 1) (h3 : x ^ 3 = 1) : x = 1 := by
  calc x = x ^ 3 * (x * x)⁻¹ := by group
    _ = 1 := by rw [h3, h2]; group

theorem invAutD_zpow_pow {b : G} {p : ℕ} (hbp : b ^ p = 1) (k : ℤ) : (b ^ k) ^ p = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hbp, one_zpow]

theorem inv_conj_comm {g x y : G} (h : x * y = y * x) :
    (g⁻¹ * x * g) * (g⁻¹ * y * g) = (g⁻¹ * y * g) * (g⁻¹ * x * g) := by
  have e1 : (g⁻¹ * x * g) * (g⁻¹ * y * g) = g⁻¹ * (x * y) * g := by group
  have e2 : (g⁻¹ * y * g) * (g⁻¹ * x * g) = g⁻¹ * (y * x) * g := by group
  rw [e1, e2, h]

theorem inv_conj_ne_one {g x : G} (h : x ≠ 1) : g⁻¹ * x * g ≠ 1 := by
  intro h1; apply h
  have := congrArg (fun y => g * y * g⁻¹) h1
  simpa [mul_assoc] using this

set_option linter.unusedSectionVars false in
theorem mul_inv_inv_sq {a b c : G} (hab : Commute a b) (hac : Commute a c)
    (hbc : Commute b c) :
    (a * b⁻¹ * c⁻¹) * (a * b⁻¹ * c⁻¹) = (a * a) * ((b * b)⁻¹ * (c * c)⁻¹) := by
  have h1 : Commute (a * b⁻¹) c⁻¹ := (hac.inv_right).mul_left (hbc.inv_inv)
  rw [← pow_two, h1.mul_pow, (hab.inv_right).mul_pow, pow_two, pow_two, pow_two, mul_inv_rev,
    mul_inv_rev, mul_assoc]

theorem mul_ne_one_of_ne {x y : G} (hx : x * x = 1) (hxy : x ≠ y) : x * y ≠ 1 := by
  intro h
  apply hxy
  have h1 : y = x⁻¹ := eq_inv_of_mul_eq_one_right h
  rw [h1]
  exact (inv_eq_of_mul_eq_one_right hx).symm

theorem mul_three_eq_one {hh : G} (h3 : hh ^ 3 = 1) : hh * hh * hh = 1 := by
  rw [← pow_three']
  exact h3

end

section

variable {G : Type} [Group G] [DecidableEq G]

omit [DecidableEq G] in
theorem y10xF_pow_mod {g : G} {p : Nat} (hg : g ^ p = 1) (k : Nat) : g ^ k = g ^ (k % p) := by
  conv_lhs => rw [← Nat.mod_add_div k p, pow_add, pow_mul, hg, one_pow, mul_one]

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_of_conj_comm {g x y : G}
    (h : (g * x * g⁻¹) * (g * y * g⁻¹) = (g * y * g⁻¹) * (g * x * g⁻¹)) : x * y = y * x :=
  calc x * y = g⁻¹ * ((g * x * g⁻¹) * (g * y * g⁻¹)) * g := by group
    _ = g⁻¹ * ((g * y * g⁻¹) * (g * x * g⁻¹)) * g := by rw [h]
    _ = y * x := by group

omit [Finite G] in
theorem conj_comm_eq_inv {x k : G} (hxx : x * x = 1) :
    x * (x * k * x⁻¹ * k⁻¹) * x⁻¹ = (x * k * x⁻¹ * k⁻¹)⁻¹ := by
  have hxx' : x⁻¹ * x⁻¹ = 1 := by rw [← mul_inv_rev, hxx, inv_one]
  rw [eq_inv_iff_mul_eq_one]
  calc x * (x * k * x⁻¹ * k⁻¹) * x⁻¹ * (x * k * x⁻¹ * k⁻¹)
      = (x * x) * k * (x⁻¹ * x⁻¹) * k⁻¹ := by group
    _ = 1 := by rw [hxx, hxx']; group

omit [Finite G] in
theorem conj_eq_conj_iff (g x y : G) : g * x * g⁻¹ = g * y * g⁻¹ ↔ x = y :=
  ⟨fun h => mul_left_cancel (mul_right_cancel h), fun h => by rw [h]⟩

omit [Finite G] in
theorem conj_inv_of {n x y : G} (h : n * x * n⁻¹ = y) : n⁻¹ * y * n = x := by
  rw [← h]; group

omit [Finite G] in
theorem conj_mul_comm_iff {x a h : G} (hxa : x * a = a * x) :
    (x * h * x⁻¹) * a = a * (x * h * x⁻¹) ↔ h * a = a * h := by
  have hxi : x⁻¹ * a = a * x⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hxa, mul_assoc, mul_inv_cancel, mul_one]
  have e1 : (x * h * x⁻¹) * a = x * (h * a) * x⁻¹ := by
    calc (x * h * x⁻¹) * a = x * h * (x⁻¹ * a) := by group
      _ = x * h * (a * x⁻¹) := by rw [hxi]
      _ = x * (h * a) * x⁻¹ := by group
  have e2 : a * (x * h * x⁻¹) = x * (a * h) * x⁻¹ := by
    calc a * (x * h * x⁻¹) = (a * x) * h * x⁻¹ := by group
      _ = (x * a) * h * x⁻¹ := by rw [hxa]
      _ = x * (a * h) * x⁻¹ := by group
  rw [e1, e2]
  constructor
  · intro h'
    exact mul_left_cancel (mul_right_cancel h')
  · intro hh
    rw [hh]

omit [Finite G] in
theorem conj_pow_inv (g x : G) (k : ℕ) : (g⁻¹ * x * g) ^ k = g⁻¹ * x ^ k * g := by
  simpa using conj_pow (a := g⁻¹) (b := x) (i := k)

omit [Finite G] in
theorem dec_conj_commute (g a b : G) (hab : a * b = b * a) :
    g * a * g⁻¹ * (g * b * g⁻¹) = g * b * g⁻¹ * (g * a * g⁻¹) := by
  calc g * a * g⁻¹ * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group
    _ = g * (b * a) * g⁻¹ := by rw [hab]
    _ = g * b * g⁻¹ * (g * a * g⁻¹) := by group

set_option linter.unusedSectionVars false in
omit [Finite G] in
theorem inv_pow_eq {u : G} (hu3 : u ^ 3 = 1) (i : ℕ) : (u ^ i)⁻¹ = u ^ (2 * i) :=
  inv_eq_of_mul_eq_one_right (by
    rw [← pow_add, show i + 2 * i = 3 * i by ring, pow_mul, hu3, one_pow])

omit [Finite G] in
theorem mul_self_eq_inv_of_cube {c : G} (hc : c ^ 3 = 1) : c * c = c⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pow_three', hc]

omit [Finite G] in
theorem zpow_cube {t : G} (ht : t ^ 3 = 1) (k : ℤ) : (t ^ k) ^ 3 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht, one_zpow]

omit [Finite G] in
theorem zpow_eq_of_dvd {x : G} (hx : x ^ 3 = 1) {i j : ℤ} (h : (3 : ℤ) ∣ i - j) :
    x ^ i = x ^ j := by
  obtain ⟨m, hm⟩ := h
  have h3 : x ^ (3 : ℤ) = 1 := by exact_mod_cast hx
  rw [show i = j + 3 * m by omega, zpow_add, zpow_mul, h3, one_zpow, mul_one]

end

section

variable {G : Type} [Group G] [Finite G] {b : G} {b₁ : G} {b₂ : G}

omit [Finite G] in
theorem six_coord {x : G} (hx : x ∈ ({b, b⁻¹, b₁, b₁⁻¹, b₂, b₂⁻¹} : Set G)) :
    ∃ a c d : ℤ, x = b ^ a * b₁ ^ c * b₂ ^ d ∧
      ((a = 1 ∧ c = 0 ∧ d = 0) ∨ (a = -1 ∧ c = 0 ∧ d = 0) ∨ (a = 0 ∧ c = 1 ∧ d = 0) ∨
        (a = 0 ∧ c = -1 ∧ d = 0) ∨ (a = 0 ∧ c = 0 ∧ d = 1) ∨ (a = 0 ∧ c = 0 ∧ d = -1)) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 0, 0, by simp, by simp⟩
  · exact ⟨-1, 0, 0, by simp, by simp⟩
  · exact ⟨0, 1, 0, by simp, by simp⟩
  · exact ⟨0, -1, 0, by simp, by simp⟩
  · exact ⟨0, 0, 1, by simp, by simp⟩
  · exact ⟨0, 0, -1, by simp, by simp⟩

end

section

variable {G : Type} [Group G] [Finite G] {u : G}

omit [Finite G] in
theorem oneZ_comm {T b : G} (hT : T = 1 ∨ T = u) (hb : b * u = u * b) :
    T * b = b * T := by
  rcases hT with rfl | rfl
  · simp
  · exact hb.symm

end

section

variable {G : Type} [Group G] [Finite G] {σ : G}

omit [Finite G] in
lemma swap_conj_mul (a b : G) : σ * (a * b) * σ⁻¹ = (σ * a * σ⁻¹) * (σ * b * σ⁻¹) := by group

end

section

variable {H : Type*} [Group H]

theorem conj_mul_distrib (x a b : H) : x⁻¹ * (a * b) * x = (x⁻¹ * a * x) * (x⁻¹ * b * x) := by group

theorem mul_eq_inv_mul_of_conj {x y : H} (hx : x * x = 1) (h : x * y * x = y⁻¹) : x * y = y⁻¹ * x := by
  calc x * y = x * y * x * x := by rw [mul_assoc (x * y) x x, hx, mul_one]
    _ = y⁻¹ * x := by rw [h]

theorem pow_mod3 {x : H} (hx : x ^ 3 = 1) (n : ℕ) : x ^ (n % 3) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, hx, one_pow, one_mul]

end

section

variable {H : Type*} [Group H] {z : H}

theorem sqA_mul (hzz : z * z = 1) {a b : H} (ha : a = 1 ∨ a = z) (hb : b = 1 ∨ b = z) :
    a * b = 1 ∨ a * b = z := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, hzz]

end

section

variable {J : Type*} [Group J]

theorem sq_swap_eq_one {p q : J} (h : (p * q) ^ 2 = 1) : (q * p) ^ 2 = 1 := by
  have : (q * p) ^ 2 = q * (p * q) ^ 2 * q⁻¹ := by
    simp only [pow_two]; group
  rw [this, h]; group

end

section

variable {M : Type*} [Group M]

theorem pow_mod_three {z : M} (hz : z ^ 3 = 1) (n : ℕ) : z ^ n = z ^ (n % 3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hz, one_pow, mul_one]

end

section

variable {W : Type*} [CommGroup W]

theorem mul_self_eq_one_of_sq (h2 : ∀ w : W, w ^ 2 = 1) (w : W) : w * w = 1 := by
  rw [← sq, h2]

end

section

variable {W : Type*} [CommGroup W] [Finite W]

omit [Finite W] in
theorem inv_eq_self_of (hW : ∀ w : W, w ^ 2 = 1) (w : W) : w⁻¹ = w := by
  rw [inv_eq_iff_mul_eq_one, ← pow_two, hW]

end

section

variable {W : Type} [CommGroup W]

theorem inv_eq_self_of_exp (hW : ∀ w : W, w ^ 2 = 1) (w : W) : w⁻¹ = w :=
  inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hW w)

theorem inv_eq_self_of_sq_one (hW : ∀ w : W, w * w = 1) (w : W) : w⁻¹ = w :=
  inv_eq_of_mul_eq_one_right (hW w)

theorem mul_self_eq_one' (hW : ∀ w : W, w ^ 2 = 1) (a : W) : a * a = 1 := by
  rw [← sq]
  exact hW a

end

section

variable {X : Type*} [Group X]

theorem commute_of_rel {x y : X} (h : x⁻¹ * y⁻¹ * x * y = 1) : Commute x y := by
  have h' : (y * x)⁻¹ * (x * y) = 1 := by
    calc (y * x)⁻¹ * (x * y) = x⁻¹ * y⁻¹ * x * y := by group
      _ = 1 := h
  exact (inv_mul_eq_one.mp h').symm

theorem pow_three_cases {z : X} (hz3 : z ^ 3 = 1) (i : ℕ) :
    z ^ i = 1 ∨ z ^ i = z ∨ z ^ i = z⁻¹ := by
  have h : z ^ i = z ^ (i % 3) := by
    conv_lhs => rw [← Nat.mod_add_div i 3, pow_add, pow_mul, hz3, one_pow, mul_one]
  rw [h]
  have : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
  interval_cases hi : i % 3
  · left; simp
  · right; left; simp
  · right; right
    have : z ^ 2 * z = 1 := by rw [← pow_succ]; exact hz3
    exact eq_inv_of_mul_eq_one_left this

end

section

variable {X : Type*} [Group X] {a : X} {b : X}

end

section

variable {X : Type*} [Group X] {x : X} {t : X}

theorem conj_pow_of_conj_eq_inv (htx : t * x * t⁻¹ = x⁻¹) (i : ℕ) : t * x ^ i * t⁻¹ = (x ^ i)⁻¹ := by
  rw [← conj_pow, htx, inv_pow]

end

section

variable {X : Type*} [Group X] {z : X}

theorem pow_of_mul_self (hz2 : z * z = 1) (n : ℕ) : z ^ n = 1 ∨ z ^ n = z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with h | h
    · right
      rw [pow_succ, h, one_mul]
    · left
      rw [pow_succ, h, hz2]

end

section

variable {X : Type} [Group X]

theorem y_pow_eq {b : X} (hb3 : b ^ 3 = 1) (j : ℕ) : b ^ j = b ^ (j % 3) := by
  conv_lhs => rw [← Nat.div_add_mod j 3, pow_add, pow_mul, hb3, one_pow, one_mul]

end

section

variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem dih_left_pow {a b : X} (ha : a * a = 1) (hb : b * b = 1) (m : ℕ) :
    a * (a * b) ^ m * a⁻¹ = ((a * b) ^ m)⁻¹ := by
  have hai : a⁻¹ = a := (eq_inv_of_mul_eq_one_left ha).symm
  have hbi : b⁻¹ = b := (eq_inv_of_mul_eq_one_left hb).symm
  have h1 : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    rw [mul_inv_rev, hai, hbi]
    calc a * (a * b) * a = (a * a) * b * a := by group
      _ = b * a := by rw [ha, one_mul]
  rw [← conj_pow, h1, inv_pow]

omit [Finite X] in
theorem vc_zpow_mod3 {δ : X} (hδ : δ ^ 3 = 1) (k : ℤ) :
    δ ^ k = 1 ∨ δ ^ k = δ ∨ δ ^ k = δ * δ := by
  have hδ' : δ ^ (3 : ℤ) = 1 := by rw [zpow_ofNat]; exact hδ
  rw [zpow_eq_zpow_emod k hδ']
  have h : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [h]
  · left; exact zpow_zero δ
  · right; left; exact zpow_one δ
  · right; right; rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_two]

end

section

variable {Y : Type*} [Group Y]

theorem conj_id_two (a b t : Y) : a * (b * t * b⁻¹) * a⁻¹ = (a * b) * t * (a * b)⁻¹ := by group

end

section

variable {Γ : Type*} [Group Γ] {s : Γ} {c : Γ} {k : ℤ}

end

section

variable {Γ : Type} [Group Γ]

set_option linter.unusedSectionVars false in
theorem braid_conj {a b : Γ} (ha : a * a = 1) (hb : b * b = 1) (h3 : (a * b) ^ 3 = 1) :
    a * b * a * b⁻¹ * a⁻¹ = b := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have h3' : a * b * a * b * a * b = 1 := by
    have : (a * b) ^ 3 = a * b * a * b * a * b := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rwa [this] at h3
  rw [hai, hbi]
  calc a * b * a * b * a = (a * b * a * b * a * b) * b⁻¹ := by group
    _ = b := by rw [h3', one_mul, hbi]

end

section

theorem B_comm_conj_pow3 {H : Type*} [Group H] {y : H} (hy3 : y ^ 3 = 1) (a : H) :
    y * (y * (y * a * y⁻¹) * y⁻¹) * y⁻¹ = a := by
  have h : y * (y * (y * a * y⁻¹) * y⁻¹) * y⁻¹ = y ^ 3 * a * (y ^ 3)⁻¹ := by
    simp only [pow_three]
    group
  rw [h, hy3, one_mul, inv_one, mul_one]

theorem a1413CaseI_conj_zpow_eq {G : Type*} [Group G] {x t : G}
    (h : x * t = t * x) (n : ℤ) : x * t ^ n * x⁻¹ = t ^ n := by
  have hconj : MulAut.conj x t = t := by rw [MulAut.conj_apply, h]; group
  calc x * t ^ n * x⁻¹ = (MulAut.conj x) (t ^ n) := by rw [← MulAut.conj_apply]
    _ = ((MulAut.conj x) t) ^ n := by rw [map_zpow]
    _ = t ^ n := by rw [hconj]

theorem blk_grp {G : Type*} [Group G] {x y z : G} (hz : x * z = z * x)
    (h : (x * y * x⁻¹)⁻¹ * y = z) : y * x = x * y * z := by
  have e1 : y = x * y * x⁻¹ * z := inv_mul_eq_iff_eq_mul.1 h
  calc y * x = (x * y * x⁻¹ * z) * x := by rw [← e1]
    _ = x * y * (x⁻¹ * (z * x)) := by simp only [mul_assoc]
    _ = x * y * (x⁻¹ * (x * z)) := by rw [hz]
    _ = x * y * z := by rw [inv_mul_cancel_left]

theorem burnsideJ27_j28_inv_iff {G : Type} [Group G] {x0 s : G} (hx : x0 ^ 2 = 1) :
    (x0 * s) ^ 2 = 1 ↔ x0 * s * x0⁻¹ = s⁻¹ := by
  have hxx : x0 * x0 = 1 := by rw [← pow_two]; exact hx
  have hinv : x0⁻¹ = x0 := inv_eq_of_mul_eq_one_right hxx
  rw [hinv, pow_two]
  constructor
  · intro h
    have : x0 * s * x0 * s = 1 := by simpa [mul_assoc] using h
    exact eq_inv_of_mul_eq_one_left this
  · intro h
    calc x0 * s * (x0 * s) = (x0 * s * x0) * s := by group
      _ = s⁻¹ * s := by rw [h]
      _ = 1 := inv_mul_cancel s

theorem comm_adjust {G : Type*} [Group G] {a b u v : G} (hua : Commute u a)
    (hub : Commute u b) (hva : Commute v a) (hvb : Commute v b) (huv : Commute u v) :
    (u * a) * (v * b) * (u * a)⁻¹ * (v * b)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have hX : Commute u (a * v * b * a⁻¹) :=
    ((hua.mul_right huv).mul_right hub).mul_right hua.inv_right
  have hw : Commute v (a * b * a⁻¹ * b⁻¹) :=
    ((hva.mul_right hvb).mul_right hva.inv_right).mul_right hvb.inv_right
  calc (u * a) * (v * b) * (u * a)⁻¹ * (v * b)⁻¹
      = u * (a * v * b * a⁻¹) * u⁻¹ * b⁻¹ * v⁻¹ := by group
    _ = (a * v * b * a⁻¹) * b⁻¹ * v⁻¹ := by rw [hX.mul_inv_cancel]
    _ = (v * a) * b * a⁻¹ * b⁻¹ * v⁻¹ := by rw [hva.symm.eq]
    _ = v * (a * b * a⁻¹ * b⁻¹) * v⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := hw.mul_inv_cancel

theorem comm_ident {V : Type} [CommGroup V] (p q s c : V) :
    (p * q * s⁻¹)⁻¹ * (q * s⁻¹ * c) = (p * c⁻¹)⁻¹ := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

theorem comm_mul_central_left {M : Type*} [Group M] {a b w : M}
    (hwb : w * b = b * w) : a * w * b * (a * w)⁻¹ * b⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  calc a * w * b * (a * w)⁻¹ * b⁻¹ = a * (w * b) * w⁻¹ * a⁻¹ * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [hwb]; group

theorem comm_mul_central_right {M : Type*} [Group M] {a b w : M}
    (hwa : w * a = a * w) : a * (b * w) * a⁻¹ * (b * w)⁻¹ = a * b * a⁻¹ * b⁻¹ := by
  have hwa' : w * a⁻¹ = a⁻¹ * w := (show Commute w a from hwa).inv_right.eq
  calc a * (b * w) * a⁻¹ * (b * w)⁻¹ = a * b * (w * a⁻¹) * w⁻¹ * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [hwa']; group

theorem commutator_mul_mul {Y : Type} [Group Y] {t t' u w : Y}
    (h1 : u * t' = t' * u) (h2 : u * w = w * u) (h3 : w * t = t * w) :
    (t * u) * (t' * w) * (t * u)⁻¹ * (t' * w)⁻¹ = t * t' * t⁻¹ * t'⁻¹ := by
  have hu : Commute u t' := h1
  have huw : Commute u w := h2
  have hw : Commute w t := h3
  have e1 : u * (t' * w) * u⁻¹ = t' * w := (hu.mul_right huw).mul_inv_cancel
  have e2 : w * t⁻¹ * w⁻¹ = t⁻¹ := hw.inv_right.mul_inv_cancel
  calc (t * u) * (t' * w) * (t * u)⁻¹ * (t' * w)⁻¹
      = t * (u * (t' * w) * u⁻¹) * t⁻¹ * w⁻¹ * t'⁻¹ := by group
    _ = t * (t' * w) * t⁻¹ * w⁻¹ * t'⁻¹ := by rw [e1]
    _ = t * t' * (w * t⁻¹ * w⁻¹) * t'⁻¹ := by group
    _ = t * t' * t⁻¹ * t'⁻¹ := by rw [e2]

theorem commutator_pow_eq_one_of_commute {G : Type} [Group G] {g u : G} {p : ℕ}
    (hz : Commute (g * u * g⁻¹ * u⁻¹) u) (hu : u ^ p = 1) : (g * u * g⁻¹ * u⁻¹) ^ p = 1 := by
  have h1 : g * u * g⁻¹ = (g * u * g⁻¹ * u⁻¹) * u := by group
  have h2 : (g * u * g⁻¹) ^ p = 1 := by rw [conj_pow, hu, mul_one, mul_inv_cancel]
  rwa [h1, hz.mul_pow, hu, mul_one] at h2

theorem commute_conj_inv_E8 {G : Type} [Group G] (g : G) {P Q : G} (h : Commute P Q) :
    Commute (g⁻¹ * P * g) (g⁻¹ * Q * g) := by
  show (g⁻¹ * P * g) * (g⁻¹ * Q * g) = (g⁻¹ * Q * g) * (g⁻¹ * P * g)
  calc (g⁻¹ * P * g) * (g⁻¹ * Q * g) = g⁻¹ * (P * Q) * g := by group
    _ = g⁻¹ * (Q * P) * g := by rw [h.eq]
    _ = (g⁻¹ * Q * g) * (g⁻¹ * P * g) := by group

theorem commute_conj_of {Γ : Type*} [Group Γ] (a b c : Γ)
    (h : a⁻¹ * b * a * c = c * (a⁻¹ * b * a)) : b * (a * c * a⁻¹) = a * c * a⁻¹ * b := by
  calc b * (a * c * a⁻¹) = a * (a⁻¹ * b * a * c) * a⁻¹ := by group
    _ = a * (c * (a⁻¹ * b * a)) * a⁻¹ := by rw [h]
    _ = a * c * a⁻¹ * b := by group

theorem commute_of_commutator_eq_one {G : Type*} [Group G] {a b : G} (h : a * b * a⁻¹ * b⁻¹ = 1) :
    Commute a b :=
  mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h)

lemma conj_comm_a {G : Type} [Group G] {a u z : G}
    (hu : u * a = a * u) (hz : z * a = a * z) :
    (u * z * u⁻¹) * a = a * (u * z * u⁻¹) := by
  have hu' : u⁻¹ * a = a * u⁻¹ := by
    calc u⁻¹ * a = (u⁻¹ * a * u) * u⁻¹ := by group
      _ = a * u⁻¹ := by
        have h : u⁻¹ * a * u = a := by
          calc u⁻¹ * a * u = u⁻¹ * (a * u) := by group
            _ = u⁻¹ * (u * a) := by rw [hu.symm]
            _ = a := by group
        rw [h]
  calc (u * z * u⁻¹) * a = u * z * (u⁻¹ * a) := by group
    _ = u * z * (a * u⁻¹) := by rw [hu']
    _ = u * (z * a) * u⁻¹ := by group
    _ = u * (a * z) * u⁻¹ := by rw [hz]
    _ = u * a * z * u⁻¹ := by group
    _ = a * u * z * u⁻¹ := by rw [hu]
    _ = a * (u * z * u⁻¹) := by group

theorem conj_comm_identity {G : Type*} [Group G] (a n w : G) :
    (a * n * a⁻¹) * w * (a * n * a⁻¹)⁻¹ * w⁻¹ =
      a * (n * (a⁻¹ * w * a) * n⁻¹ * (a⁻¹ * w * a)⁻¹) * a⁻¹ := by
  group

theorem conj_comm_p42 {H : Type*} [Group H] (c : H) {p q : H} (h : p * q = q * p) :
    c⁻¹ * p * c * (c⁻¹ * q * c) = c⁻¹ * q * c * (c⁻¹ * p * c) := by
  calc c⁻¹ * p * c * (c⁻¹ * q * c) = c⁻¹ * (p * q) * c := by group
    _ = c⁻¹ * (q * p) * c := by rw [h]
    _ = c⁻¹ * q * c * (c⁻¹ * p * c) := by group

theorem conj_conj_eq_sq {G : Type*} [Group G] (t x : G) :
    t * (t * x * t⁻¹) * t⁻¹ = t ^ 2 * x * (t ^ 2)⁻¹ := by
  rw [pow_two, mul_inv_rev]
  simp only [mul_assoc]

theorem conj_eq_iff_comm {G : Type*} [Group G] (a b : G) :
    a * b * a⁻¹ = b ↔ a * b = b * a := by
  rw [mul_inv_eq_iff_eq_mul]

lemma conj_inv_of_conj_inv {G : Type*} [Group G] {x r : G}
    (h : x * r * x⁻¹ = r⁻¹) : x * r⁻¹ * x⁻¹ = r := by
  have h' := congrArg Inv.inv h
  rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv] at h'
  simpa only [mul_assoc] using h'

theorem conj_mul_eq_inv_of_sq {G : Type*} [Group G] {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    x * (x * y) * x⁻¹ = (x * y)⁻¹ := by
  have hx' : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by rw [← sq, hx])
  have hy' : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by rw [← sq, hy])
  rw [mul_inv_rev, hx', hy', ← mul_assoc, ← sq, hx, one_mul]

lemma conj_pow3 {G : Type*} [Group G] (x c : G) :
    (x⁻¹ * c * x) ^ 3 = x⁻¹ * c ^ 3 * x := by
  rw [show x⁻¹ * c * x = (MulAut.conj x⁻¹) c by rw [MulAut.conj_apply, inv_inv], ← map_pow,
    MulAut.conj_apply, inv_inv]

theorem conj_pow_eq_mul_pow189 {G : Type*} [Group G] {y t c : G} (hc : ∀ g : G, g * c = c * g)
    (h : y * t * y⁻¹ = t * c) (n : ℕ) : y ^ n * t * (y ^ n)⁻¹ = t * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcn : y⁻¹ * c ^ n = c ^ n * y⁻¹ := Commute.pow_right (hc y⁻¹) n
    calc y ^ (n + 1) * t * (y ^ (n + 1))⁻¹ = y * (y ^ n * t * (y ^ n)⁻¹) * y⁻¹ := by
          rw [pow_succ', _root_.mul_inv_rev]; simp only [mul_assoc]
      _ = y * t * (y⁻¹ * c ^ n) := by rw [ih, hcn]; simp only [mul_assoc]
      _ = t * c ^ (n + 1) := by rw [← mul_assoc, h, pow_succ', mul_assoc]

lemma conj_pow_of_dihedral {Λ : Type} [Group Λ] {s t : Λ} (hs : s * s = 1)
    (ht : t * t = 1) (k : ℕ) : s * (s * t) ^ k * s = ((s * t) ^ k)⁻¹ := by
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hconj : s * (s * t) * s⁻¹ = (s * t)⁻¹ := by
    rw [hsi, ← mul_assoc s s t, hs, one_mul, mul_inv_rev, hsi, hti]
  have h : (s * (s * t) * s⁻¹) ^ (k : ℤ) = s * (s * t) ^ (k : ℤ) * s⁻¹ :=
    conj_zpow (a := s) (b := s * t) (i := (k : ℤ))
  rw [hconj] at h
  rw [inv_zpow] at h
  rw [zpow_natCast] at h
  rw [hsi] at h
  exact h.symm

theorem conj_prod_of_comm {G : Type*} [Group G] {gβ g' x z' : G}
    (h1 : g' * x = x * g')
    (hK : gβ * (g' * z' * g'⁻¹) = (g' * z' * g'⁻¹) * gβ) :
    (gβ * g') * (x * z') * (gβ * g')⁻¹ = (gβ * x * gβ⁻¹) * (g' * z' * g'⁻¹) := by
  have hK' : (g' * z' * g'⁻¹) * gβ⁻¹ = gβ⁻¹ * (g' * z' * g'⁻¹) := by
    calc (g' * z' * g'⁻¹) * gβ⁻¹
        = gβ⁻¹ * (gβ * (g' * z' * g'⁻¹)) * gβ⁻¹ := by group
      _ = gβ⁻¹ * ((g' * z' * g'⁻¹) * gβ) * gβ⁻¹ := by rw [hK]
      _ = gβ⁻¹ * (g' * z' * g'⁻¹) := by group
  calc (gβ * g') * (x * z') * (gβ * g')⁻¹
      = gβ * (g' * x) * z' * (g'⁻¹ * gβ⁻¹) := by group
    _ = gβ * (x * g') * z' * (g'⁻¹ * gβ⁻¹) := by rw [h1]
    _ = gβ * x * ((g' * z' * g'⁻¹) * gβ⁻¹) := by group
    _ = gβ * x * (gβ⁻¹ * (g' * z' * g'⁻¹)) := by rw [hK']
    _ = (gβ * x * gβ⁻¹) * (g' * z' * g'⁻¹) := by group

theorem conj_sq_swap {Y : Type*} [Group Y] {r x y : Y} (hr : r * r = 1) :
    r * (x * (r * y * r⁻¹)) * r⁻¹ = (r * x * r⁻¹) * y := by
  rw [inv_eq_of_mul_eq_one_right hr]
  calc r * (x * (r * y * r)) * r = r * x * r * y * (r * r) := by group
    _ = (r * x * r) * y := by rw [hr]; group

lemma conj_three_inputs2311q {M : Type*} [Group M] (g x : M) (hg : g ^ 3 = 1) :
    g * (g * (g * x * g⁻¹) * g⁻¹) * g⁻¹ = x := by
  have h : g * (g * (g * x * g⁻¹) * g⁻¹) * g⁻¹ = g ^ 3 * x * (g ^ 3)⁻¹ := by
    simp [pow_succ, mul_assoc]
  rw [h, hg]
  simp

lemma conj_zpow_a {X : Type} [Group X] {g d : X} {u : ℤ} (hu : d * g * d⁻¹ = g ^ u)
    (e : ℤ) : d * g ^ e * d⁻¹ = g ^ (u * e) := by
  rw [← conj_zpow, hu, ← zpow_mul]

theorem ct_rt_conj_pow_two {G : Type*} [Group G] {g s : G} (hs : s ^ 2 = 1) :
    (g * s * g⁻¹) ^ 2 = 1 := by
  rw [conj_pow, hs]
  group

lemma dihedralInv_conj_pow {G : Type*} [Group G] {x r : G}
    (h : x * r * x⁻¹ = r⁻¹) (j : ℕ) : x * r ^ j * x⁻¹ = (r⁻¹) ^ j := by
  have hxr : (MulAut.conj x) r = r⁻¹ := by rw [MulAut.conj_apply]; exact h
  have h' := map_pow (MulAut.conj x) r j
  rw [hxr] at h'
  rwa [MulAut.conj_apply] at h'

lemma dihedral_inv {Q : Type*} [Group Q] {a b : Q}
    (ha : a * a = 1) (hb : b * b = 1) : (a * b)⁻¹ = b * a := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb]

theorem div_const_normalize {G : Type} [CommGroup G] (d x y : G) :
    (d * x) * (d * y)⁻¹ = x * y⁻¹ := by
  rw [← div_eq_mul_inv, ← div_eq_mul_inv x y, div_eq_div_iff_mul_eq_mul, mul_comm d x, mul_assoc]

theorem excPayQ_pow_eq_inv_of_dvd_add_one {G : Type*} [Group G] {p m : ℕ} {x : G}
    (hx : x ^ p = 1) (h : p ∣ m + 1) : x ^ m = x⁻¹ := by
  obtain ⟨k, hk⟩ := h
  have h1 : x ^ (m + 1) = 1 := by rw [hk, pow_mul, hx, one_pow]
  rw [pow_add, pow_one] at h1
  exact mul_eq_one_iff_eq_inv.mp h1

theorem exists_pow_eq_of_pow_eq {G : Type*} [CommGroup G] {m p n : ℕ} (hm : ∀ x : G, x ^ m = 1)
    (hcop : Nat.Coprime p (Nat.gcd n m)) {δ u : G} (h : δ ^ p = u ^ n) :
    ∃ w : G, w ^ n = δ := by
  obtain ⟨x, y, hxy⟩ : IsCoprime (p : ℤ) ((Nat.gcd n m : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hcop
  have hg := Nat.gcd_eq_gcd_ab n m
  refine ⟨u ^ x * δ ^ (y * Nat.gcdA n m), ?_⟩
  have h1 : (u ^ x) ^ n = δ ^ (p * x) := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, ← h,
      ← zpow_natCast, ← _root_.zpow_mul]
  have h2 : (δ ^ (y * Nat.gcdA n m)) ^ n = δ ^ (y * Nat.gcdA n m * n) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
  have h3 : (p : ℤ) * x + y * Nat.gcdA n m * n = 1 + m * (-(y * Nat.gcdB n m)) := by
    have : (p : ℤ) * x + y * ((n : ℤ) * Nat.gcdA n m + m * Nat.gcdB n m) = 1 := by
      rw [← hg]
      linarith
    linarith
  rw [mul_pow, h1, h2, ← _root_.zpow_add, h3, _root_.zpow_add, zpow_one, _root_.zpow_mul,
    zpow_natCast, hm δ, _root_.one_zpow, mul_one]

theorem famKernel_conj_mul_conj {G : Type*} [Group G] {m n x y z : G}
    (hn : n * x * n⁻¹ = y) (hm : m * y * m⁻¹ = z) : (m * n) * x * (m * n)⁻¹ = z := by
  rw [show (m * n) * x * (m * n)⁻¹ = m * (n * x * n⁻¹) * m⁻¹ by group, hn, hm]

theorem four_mul {G : Type} [Group G] {z t x y : G} (hzz : z * z = 1) (htt : t * t = 1)
    (hzt : t * z = z * t)
    (hx : x = 1 ∨ x = z ∨ x = t ∨ x = z * t)
    (hy : y = 1 ∨ y = z ∨ y = t ∨ y = z * t) :
    x * y = 1 ∨ x * y = z ∨ x * y = t ∨ x * y = z * t := by
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · left; rw [one_mul]
  · right; left; rw [one_mul]
  · right; right; left; rw [one_mul]
  · right; right; right; rw [one_mul]
  · right; left; rw [mul_one]
  · left; rw [hzz]
  · right; right; right; rfl
  · right; right; left; rw [← mul_assoc, hzz, one_mul]
  · right; right; left; rw [mul_one]
  · right; right; right; rw [hzt]
  · left; rw [htt]
  · right; left; rw [← mul_assoc, hzt, mul_assoc, htt, mul_one]
  · right; right; right; rw [mul_one]
  · right; right; left; rw [mul_assoc, hzt, ← mul_assoc, hzz, one_mul]
  · right; left; rw [mul_assoc, htt, mul_one]
  · left
    calc (z * t) * (z * t) = z * ((t * z) * t) := by group
      _ = z * ((z * t) * t) := by rw [hzt]
      _ = z * (z * (t * t)) := by group
      _ = 1 := by rw [htt, mul_one, hzz]

theorem fr_conj_prod_map {G : Type*} [Group G] (c : G) (f g : ℕ → G) (W : List ℕ)
    (h : ∀ l ∈ W, g l = c * f l * c⁻¹) :
    (W.map g).prod = c * (W.map f).prod * c⁻¹ := by
  induction W with
  | nil => simp
  | cons a W ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, h a (by simp),
      ih (fun l hl => h l (by simp [hl]))]
    group

theorem fus_conj_ne_one {G : Type} [Group G] {c g : G} (hc : c ≠ 1) : g⁻¹ * c * g ≠ 1 :=
  fun h => hc ((conj_eq_one_iff (a := g⁻¹) (b := c)).mp (by rwa [inv_inv]))

theorem fus_inv_mul_eq_of_comm {G : Type} [Group G] {c y : G} (hy : y * c = c * y) :
    y⁻¹ * c * y = c := by
  rw [mul_assoc, ← hy, inv_mul_cancel_left]

theorem fzb_q_inv {G : Type} [Group G] {q : G} (hq : q ^ 4 = 1) : q⁻¹ = q ^ 3 := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← pow_succ' q 3, show (3 : ℕ) + 1 = 4 from by norm_num]
  exact hq

lemma fzrAux_conj_sq {H : Type} [Group H] {rho a : H} (hr3 : rho ^ 3 = 1) :
    rho * (rho * a * rho⁻¹) * rho⁻¹ = rho⁻¹ * a * rho := by
  have hrinv : rho⁻¹ = rho ^ 2 := by
    have h : rho * rho ^ 2 = 1 := by rw [← pow_succ', hr3]
    exact inv_eq_of_mul_eq_one_right h
  have hsq : rho * rho = rho⁻¹ := by
    rw [← pow_two]; exact hrinv.symm
  have h4 : rho⁻¹ * rho⁻¹ = rho := by
    rw [← mul_inv_rev, hsq, inv_inv]
  calc rho * (rho * a * rho⁻¹) * rho⁻¹
      = (rho * rho) * a * (rho⁻¹ * rho⁻¹) := by group
    _ = rho⁻¹ * a * rho := by rw [hsq, h4]

theorem gconj_cancel {M : Type*} [Group M] {r s : M} (h : r * r = 1) :
    r * (r * s * r⁻¹) * r⁻¹ = s := by
  rw [inv_eq_of_mul_eq_one_right h,
    show r * (r * s * r) * r = (r * r) * s * (r * r) by simp only [mul_assoc], h, one_mul, mul_one]

lemma gconj_rho {G : Type*} [Group G] {a b x : G}
    (h : a * b = b * a) : a * (b * x * b⁻¹) * a⁻¹ = b * (a * x * a⁻¹) * b⁻¹ := by
  have hinv : b⁻¹ * a⁻¹ = a⁻¹ * b⁻¹ := by rw [← mul_inv_rev, h, mul_inv_rev]
  calc a * (b * x * b⁻¹) * a⁻¹
      = (a * b) * x * (b⁻¹ * a⁻¹) := by group
    _ = (b * a) * x * (a⁻¹ * b⁻¹) := by rw [h, hinv]
    _ = b * (a * x * a⁻¹) * b⁻¹ := by group

lemma ggKGE6b_conj_list_prod {G : Type*} [Group G] (z : G) (l : List G) :
    z⁻¹ * l.prod * z = (l.map fun x => z⁻¹ * x * z).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      show z⁻¹ * (x * xs.prod) * z = (z⁻¹ * x * z) * (z⁻¹ * xs.prod * z) by group]
    rw [ih]

lemma iii_conj_sq_eq_one {G : Type*} [Group G] {t g : G} (ht : t * t = 1) :
    (g⁻¹ * t * g) * (g⁻¹ * t * g) = 1 := by
  calc (g⁻¹ * t * g) * (g⁻¹ * t * g) = g⁻¹ * (t * t) * g := by group
    _ = 1 := by rw [ht]; group

theorem inv_mul_comm_of_mul_comm {Γ : Type} [Group Γ] {u g₀ : Γ} (hg : g₀ * u = u * g₀) :
    g₀⁻¹ * u = u * g₀⁻¹ := by
  calc g₀⁻¹ * u = g₀⁻¹ * (u * g₀) * g₀⁻¹ := by group
    _ = g₀⁻¹ * (g₀ * u) * g₀⁻¹ := by rw [hg]
    _ = u * g₀⁻¹ := by group

theorem inv_mul_zpow_mul {G : Type*} [Group G] (g y : G) (m : ℤ) :
    g⁻¹ * y ^ m * g = (g⁻¹ * y * g) ^ m := by
  have e := map_zpow (MulAut.conj g⁻¹) y m
  simp only [MulAut.conj_apply, inv_inv] at e
  exact e

theorem isMulCommutative_of_forall_sq_one
    {A : Type*} [Group A] (hA : ∀ x : A, x ^ 2 = 1) :
    IsMulCommutative A := by
  refine IsMulCommutative.mk <| Std.Commutative.mk ?_
  intro a b
  have hinv : ∀ x : A, x⁻¹ = x := by
    intro x
    have hx : x * x = 1 := by
      simpa [pow_two] using hA x
    calc
      x⁻¹ = x⁻¹ * 1 := by simp
      _ = x⁻¹ * (x * x) := by rw [hx]
      _ = x := by simp
  calc
    a * b = (a * b)⁻¹ := (hinv (a * b)).symm
    _ = b⁻¹ * a⁻¹ := by simp
    _ = b * a := by rw [hinv a, hinv b]

theorem item1924_cube_conj {G : Type*} [Group G] (k x : G) (hx : x ^ 3 = 1) :
    (k⁻¹ * x * k) ^ 3 = 1 := by
  have h := conj_pow (a := k⁻¹) (b := x) (i := 3)
  rw [inv_inv, hx, mul_one, inv_mul_cancel] at h
  exact h

theorem kgLangS1ALinCoreAux_zpow_pow_eq_one {G : Type*} [Group G] (u : G) {p : ℕ}
    (hp : u ^ p = 1) (n : ℤ) : (u ^ n) ^ p = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hp, one_zpow]

theorem klein_identities {G : Type*} [Group G] {x y : G} (hx : x * x = 1) (hy : y * y = 1)
    (hxy : x * y = y * x) : x * (x * y) = y ∧ y * x = x * y ∧ y * (x * y) = x ∧
      x * y * x = y ∧ x * y * y = x ∧ x * y * (x * y) = 1 := by
  have e4 : x * y * x = y := by rw [mul_assoc, ← hxy, ← mul_assoc, hx, one_mul]
  exact ⟨by rw [← mul_assoc, hx, one_mul], hxy.symm,
    by rw [← mul_assoc, ← hxy, mul_assoc, hy, mul_one], e4, by rw [mul_assoc, hy, mul_one],
    by rw [← mul_assoc, e4, hy]⟩

theorem l3_comm_prod_eq_one {G : Type} [CommGroup G] (u v : G) : u * v * u⁻¹ * v⁻¹ = 1 := by
  rw [mul_comm u v]
  simp

theorem latc_prod_inv_eq_reverse_prod {M : Type} [Group M] (l : List M)
    (h : ∀ x ∈ l, x⁻¹ = x) : l.prod⁻¹ = l.reverse.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons, mul_inv_rev, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

lemma list_prod_map_ite {M : Type*} [Group M] {α : Type*} [DecidableEq α]
    {L : List α} (hL : L.Nodup) {a : α} (ha : a ∈ L) (x : M) :
    (L.map fun b => if b = a then x else 1).prod = x := by
  induction L with
  | nil => exact absurd ha (List.not_mem_nil)
  | cons b L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨hbL, hL⟩ := hL
    rw [List.map_cons, List.prod_cons]
    by_cases hba : b = a
    · rw [ite_eq_left hba]
      have hzero : ∀ c ∈ L, (if c = a then x else 1) = 1 := by
        intro c hc
        rw [ite_eq_right]
        intro h
        exact hbL (by rw [hba, ← h]; exact hc)
      rw [List.prod_eq_one (fun y hy => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        exact hzero c hc), mul_one]
    · rw [ite_eq_right hba]
      have haL : a ∈ L := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd h.symm hba
        · exact h
      rw [ih hL haL, one_mul]

theorem mul_comm_conj_iff {G : Type} [Group G] (l a b : G) :
    (l⁻¹ * a * l) * (l⁻¹ * b * l) = (l⁻¹ * b * l) * (l⁻¹ * a * l) ↔ a * b = b * a := by
  constructor
  · intro h
    have h' : l⁻¹ * (a * b) * l = l⁻¹ * (b * a) * l := by
      calc l⁻¹ * (a * b) * l = (l⁻¹ * a * l) * (l⁻¹ * b * l) := by group
        _ = (l⁻¹ * b * l) * (l⁻¹ * a * l) := h
        _ = l⁻¹ * (b * a) * l := by group
    exact mul_left_cancel (mul_right_cancel h')
  · intro h
    calc (l⁻¹ * a * l) * (l⁻¹ * b * l) = l⁻¹ * (a * b) * l := by group
      _ = l⁻¹ * (b * a) * l := by rw [h]
      _ = (l⁻¹ * b * l) * (l⁻¹ * a * l) := by group

theorem mul_eq_mul_inv_mul {G : Type*} [CommGroup G] {p q a b u : G} :
    p * a * (q * b)⁻¹ = (p * (b * u⁻¹)⁻¹) * (q * (a * u⁻¹)⁻¹)⁻¹ := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

theorem mul_inv_mul_mul_self {G : Type*} [Group G] {x y : G} (hx : x * x = 1) :
    (x * y * x) * x = x * y := by
  rw [mul_assoc (x * y) x x, hx, mul_one]

theorem mul_mul_inv_mul_inv_ne_one {T : Type*} [Group T] {x z : T}
    (h : x * z ≠ z * x) : x * z * x⁻¹ * z⁻¹ ≠ 1 := by
  intro h1
  apply h
  have h2 : x * z * x⁻¹ = z := by
    have := congrArg (· * z) h1
    simpa [mul_assoc] using this
  have h3 : x * z = z * x := by
    have := congrArg (· * x) h2
    simpa [mul_assoc] using this
  exact h3

lemma mul_self_mul_of_commute {G : Type*} [Group G] {a b : G} (hab : Commute a b)
    (ha : a * a = 1) (hb : b * b = 1) : (a * b) * (a * b) = 1 := by
  have h1 := hab.mul_pow 2
  simp only [pow_two] at h1
  rw [h1, ha, hb, mul_one]

theorem mul_self_mul_self_eq_one_of_pow_three {G : Type*} [Group G] {r : G}
    (h : r ^ 3 = 1) : r * (r * r) = 1 := by
  rw [show r * (r * r) = r ^ 3 by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_two, pow_one]
    group]
  exact h

lemma mul_t_t_swap {G : Type*} [Group G] {p t tau : G} (ht2 : t * t = 1) :
    (p * t) * (t * tau) = p * tau := by
  rw [← mul_assoc, mul_assoc p t t, ht2, mul_one]

theorem mul_three_of_sq {A : Type*} [CommGroup A] (w z₁ z₂ z₃ : A) (hw : w * w = 1) :
    (w * z₁) * (w * z₂) * (w * z₃) = w * (z₁ * z₂ * z₃) := by
  calc (w * z₁) * (w * z₂) * (w * z₃) = (w * w) * (w * (z₁ * z₂ * z₃)) := by ac_rfl
    _ = w * (z₁ * z₂ * z₃) := by rw [hw, one_mul]

theorem nineThree_sq_mul {X : Type} [Group X] {a b : X}
    (hcomm : a * b = b * a) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) : (a * b) ^ 2 = 1 := by
  rw [pow_two]
  have h' : b * a = a * b := hcomm.symm
  calc a * b * (a * b) = a * (b * a) * b := by group
    _ = a * (a * b) * b := by rw [h']
    _ = (a * a) * (b * b) := by group
    _ = 1 := by rw [← pow_two a, ← pow_two b, ha, hb, one_mul]

theorem p65cp_eq_one_of_coprime {G : Type*} [Group G] {y : G} {m n : ℕ} (hm : y ^ m = 1)
    (hn : y ^ n = 1) (hc : Nat.Coprime m n) : y = 1 := by
  have h1 : orderOf y ∣ Nat.gcd m n :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
  rw [hc] at h1
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)

theorem pow_eq_inv_of_cube {G : Type*} [Group G] {x : G} (hx : x ^ 3 = 1) {q : ℕ}
    (hq : q % 3 = 2) : x ^ q = x⁻¹ := by
  rw [pow_eq_pow_mod (n := 3) q hx, hq]
  exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; simpa using hx)

theorem pow_eq_pow_mod_four {G : Type} [Group G] {q : G} (hq : q ^ 4 = 1) (n : ℕ) :
    q ^ n = q ^ (n % 4) := pow_eq_pow_mod n hq

theorem pow_fin_add_of_pow_three {A : Type*} [Group A] {z : A} (hz : z ^ 3 = 1) (i j : Fin 3) :
    z ^ ((i + j : Fin 3) : ℕ) = z ^ (i : ℕ) * z ^ (j : ℕ) := by
  rw [Fin.val_add, ← pow_eq_pow_mod ((i : ℕ) + (j : ℕ)) hz, pow_add]

theorem pow_five_of_braid {H : Type*} [Group H] {a c : H} (ha : a * a = 1) (hc : c * c = 1)
    (h : a * c * a * c * a = c * a * c * a * c) : (a * c) ^ 5 = 1 := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hc' : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  calc (a * c) ^ 5 = (a * c * a * c * a) * (c * a * c * a * c) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (c * a * c * a * c) * (c⁻¹ * a⁻¹ * c⁻¹ * a⁻¹ * c⁻¹) := by rw [h, ha', hc']
    _ = 1 := by group

lemma pow_mul_rel' {D : Type*} [Group D] {ρ σ : D} (hrel : σ * ρ * σ⁻¹ = ρ⁻¹) (t : ℕ) :
    ρ ^ t * σ = σ * ρ ^ (-(t : ℤ)) := by
  have hconjInv : σ * ρ⁻¹ * σ⁻¹ = ρ := by
    have h := congrArg Inv.inv hrel
    simpa [mul_assoc] using h
  have hρσ : ρ * σ = σ * ρ⁻¹ := by
    calc
      ρ * σ = (σ * ρ⁻¹ * σ⁻¹) * σ := by rw [hconjInv]
      _ = σ * ρ⁻¹ := by group
  induction t with
  | zero => simp
  | succ t ih =>
      calc
        ρ ^ (t + 1) * σ = (ρ ^ t * ρ) * σ := by rw [pow_succ]
        _ = ρ ^ t * (ρ * σ) := by rw [mul_assoc]
        _ = ρ ^ t * (σ * ρ⁻¹) := by rw [hρσ]
        _ = (ρ ^ t * σ) * ρ⁻¹ := by rw [mul_assoc]
        _ = (σ * ρ ^ (-(t : ℤ))) * ρ⁻¹ := by rw [ih]
        _ = σ * ρ ^ (-((t + 1 : ℕ) : ℤ)) := by
          rw [mul_assoc, ← zpow_neg_one ρ, ← zpow_add]
          exact congrArg (fun e : ℤ => σ * ρ ^ e) (by omega)

lemma pow_of_involution {G : Type*} [Group G] {x : G} (hx : x ^ 2 = 1) (n : ℕ) :
    x ^ n = 1 ∨ x ^ n = x := by
  rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
  · left; rw [hm, pow_mul, hx, one_pow]
  · right; rw [hm, pow_succ, pow_mul, hx, one_pow, one_mul]

open scoped Pointwise commutatorElement IsMulCommutative in
theorem pow_two_mul_half_eq_self_of_pow_prime_eq_one
    {G : Type u} [Group G] {p r : ℕ}
    {c : G} (hc : c ^ p = 1) (hhalf : 2 * r = p + 1) :
    c ^ (2 * r) = c := by
  rw [hhalf, pow_succ, hc]
  simp

theorem q8d8_eq_one_of_commute {W : Type} [Group W] {x y z : W}
    (hxy : x * y = z * (y * x)) (hc : y * x = x * y) : z = 1 := by
  have h : z * (x * y) = 1 * (x * y) := by
    rw [one_mul]
    calc z * (x * y) = z * (y * x) := by rw [hc]
      _ = x * y := hxy.symm
  exact mul_right_cancel h

theorem q8d8_uv_sq {W : Type} [Group W] {z u v : W} (hzz : z * z = 1)
    (hzu : z * u = u * z) (hu : u * u = 1) (hv : v * v = 1) (huv : u * v = z * (v * u)) :
    u * v * (u * v) = z := by
  have hvu : v * u = z * (u * v) := by
    calc v * u = (z * z) * (v * u) := by rw [hzz, one_mul]
      _ = z * (z * (v * u)) := mul_assoc _ _ _
      _ = z * (u * v) := by rw [← huv]
  calc u * v * (u * v) = u * (v * u) * v := by simp only [mul_assoc]
    _ = u * (z * (u * v)) * v := by rw [hvu]
    _ = (u * z) * (u * v) * v := by simp only [mul_assoc]
    _ = (z * u) * (u * v) * v := by rw [← hzu]
    _ = z * (u * u) * (v * v) := by simp only [mul_assoc]
    _ = z := by rw [hu, hv, mul_one, mul_one]

theorem rckp6_mul_mem_four {G : Type*} [Group G] {x y : G}
    (hx2 : x * x = 1) (hy2 : y * y = 1) (hxy : x * y = y * x) :
    ∀ {a b : G}, a ∈ ({1, x, y, x * y} : Set G) → b ∈ ({1, x, y, x * y} : Set G) →
      a * b ∈ ({1, x, y, x * y} : Set G) := by
  have hxy' : y * x = x * y := hxy.symm
  have hxxy : x * (x * y) = y := by rw [← mul_assoc, hx2, one_mul]
  have hxyx : (x * y) * x = y := by rw [mul_assoc, hxy', ← mul_assoc, hx2, one_mul]
  have hyxy : y * (x * y) = x := by rw [← mul_assoc, hxy', mul_assoc, hy2, mul_one]
  have hxyy : (x * y) * y = x := by rw [mul_assoc, hy2, mul_one]
  have hxyxy : (x * y) * (x * y) = 1 := by
    calc (x * y) * (x * y) = x * (y * x) * y := by group
      _ = x * (x * y) * y := by rw [hxy']
      _ = (x * x) * (y * y) := by group
      _ = 1 := by rw [hx2, hy2, one_mul]
  intro a b ha hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [one_mul, mul_one, hx2, hy2, hxy', hxxy, hxyx, hyxy, hxyy, hxyxy] <;>
    tauto

theorem rho_conj_sq {G : Type*} [Group G] {r g : G} (h : r ^ 3 = 1) :
    r * (r * g * r⁻¹) * r⁻¹ = r⁻¹ * g * r := by
  have h2 : r * r = r⁻¹ := by
    have h3 : r * (r * r) = 1 := by
      rw [show r * (r * r) = r ^ 3 by
        rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_two, pow_one]
        group]
      exact h
    exact eq_inv_of_mul_eq_one_right h3
  rw [show r * (r * g * r⁻¹) * r⁻¹ = (r * r) * g * (r * r)⁻¹ by group, h2, inv_inv]

lemma sigma_conj_inv_of_sq {G : Type*} [Group G] {σ y : G} (hσ : σ ^ 2 = 1) :
    σ * (σ * y * σ⁻¹) * σ⁻¹ = y := by
  have h1 : σ * σ = 1 := by simpa only [pow_two] using hσ
  rw [show σ * (σ * y * σ⁻¹) * σ⁻¹ = (σ * σ) * y * (σ⁻¹ * σ⁻¹) by group]
  rw [h1, ← mul_inv_rev, h1, inv_one, one_mul, mul_one]

theorem sq_comm_of_inv {G : Type} [Group G] {c y : G}
    (h : c * y * c⁻¹ = y⁻¹) : c ^ 2 * y = y * c ^ 2 := by
  rw [pow_two]
  have h1 : c * c * y * (c * c)⁻¹ = y := by
    calc c * c * y * (c * c)⁻¹ = c * (c * y * c⁻¹) * c⁻¹ := by group
      _ = c * y⁻¹ * c⁻¹ := by rw [h]
      _ = (c * y * c⁻¹)⁻¹ := by rw [conj_inv]
      _ = (y⁻¹)⁻¹ := by rw [h]
      _ = y := inv_inv y
  calc c * c * y = c * c * y * (c * c)⁻¹ * (c * c) := by group
    _ = y * (c * c) := by rw [h1]

theorem sq_conj_D {H : Type*} [Group H] {S D F : H} (hFS : F * S = D * F)
    (hFD : F * D = S ^ 2 * F) (hD : D ^ 3 = 1) : F ^ 2 * D * (F ^ 2)⁻¹ = D⁻¹ := by
  have h1 : F * S * F⁻¹ = D := by rw [hFS]; group
  have h2 : F * D * F⁻¹ = S ^ 2 := by rw [hFD]; group
  have hD2 : D ^ 2 = D⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, hD]
  calc F ^ 2 * D * (F ^ 2)⁻¹ = F * (F * D * F⁻¹) * F⁻¹ := by rw [sq]; group
    _ = F * S ^ 2 * F⁻¹ := by rw [h2]
    _ = (F * S * F⁻¹) ^ 2 := by rw [conj_pow]
    _ = D⁻¹ := by rw [h1, hD2]

theorem sq_conj_S {H : Type*} [Group H] {S D F : H} (hFS : F * S = D * F)
    (hFD : F * D = S ^ 2 * F) (hS : S ^ 3 = 1) : F ^ 2 * S * (F ^ 2)⁻¹ = S⁻¹ := by
  have h1 : F * S * F⁻¹ = D := by rw [hFS]; group
  have h2 : F * D * F⁻¹ = S ^ 2 := by rw [hFD]; group
  have hS2 : S ^ 2 = S⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ, hS]
  calc F ^ 2 * S * (F ^ 2)⁻¹ = F * (F * S * F⁻¹) * F⁻¹ := by rw [sq]; group
    _ = S⁻¹ := by rw [h1, h2, hS2]

lemma sq_mul_self {T : Type} [Group T] {a : T} (ha : a ^ 3 = 1) :
    a ^ 2 * a = 1 := by
  rw [← pow_succ]
  simpa using ha

theorem sq_sq_eq_one_of_q8_lifts {G : Type} [Group G] {p q r : G}
    (hp : ∀ y, p * y = y * p) (hpp : p * p = 1)
    (hb : r * r = q * q ∨ r * r = p * (q * q))
    (hc : r * q = q⁻¹ * r ∨ r * q = p * (q⁻¹ * r)) : (q * q) * (q * q) = 1 := by
  obtain ⟨z1, hz1, hqr⟩ : ∃ z1 : G, (∀ y, z1 * y = y * z1) ∧ q * q = (r * r) * z1 := by
    rcases hb with h | h
    · exact ⟨1, fun y => by simp, by rw [mul_one, h]⟩
    · refine ⟨p, hp, ?_⟩
      calc q * q = (p * p) * (q * q) := by rw [hpp, one_mul]
        _ = p * (p * (q * q)) := mul_assoc _ _ _
        _ = p * ((q * q) * p) := by rw [hp (q * q)]
        _ = (p * (q * q)) * p := (mul_assoc _ _ _).symm
        _ = (r * r) * p := by rw [h]
  obtain ⟨z2, hz2, hz2sq, hrq⟩ :
      ∃ z2 : G, (∀ y, z2 * y = y * z2) ∧ z2 * z2 = 1 ∧ r * q * r⁻¹ = q⁻¹ * z2 := by
    rcases hc with h | h
    · exact ⟨1, fun y => by simp, mul_one 1, by rw [h]; group⟩
    · refine ⟨p, hp, hpp, ?_⟩
      calc r * q * r⁻¹ = p * (q⁻¹ * r) * r⁻¹ := by rw [h]
        _ = p * q⁻¹ := by group
        _ = q⁻¹ * p := hp q⁻¹
  have hconj : r * (q * q) * r⁻¹ = q * q := by
    calc r * (q * q) * r⁻¹
        = r * ((r * r) * z1) * r⁻¹ := by rw [← hqr]
      _ = (r * (r * r) * r⁻¹) * (r * z1 * r⁻¹) := by group
      _ = r * r * z1 := by
            rw [show r * (r * r) * r⁻¹ = r * r from by group,
                show r * z1 * r⁻¹ = z1 from by rw [← hz1 r]; group]
      _ = q * q := hqr.symm
  have hconj2 : r * (q * q) * r⁻¹ = (q * q)⁻¹ * (z2 * z2) := by
    have hsq : r * (q * q) * r⁻¹ = (q⁻¹ * z2) * (q⁻¹ * z2) := by
      calc r * (q * q) * r⁻¹
          = (r * q * r⁻¹) * (r * q * r⁻¹) := by group
        _ = (q⁻¹ * z2) * (q⁻¹ * z2) := by rw [hrq]
    rw [hsq]
    calc (q⁻¹ * z2) * (q⁻¹ * z2)
        = q⁻¹ * (z2 * q⁻¹) * z2 := by group
      _ = q⁻¹ * (q⁻¹ * z2) * z2 := by rw [hz2 q⁻¹]
      _ = (q * q)⁻¹ * (z2 * z2) := by group
  have hseq : q * q = (q * q)⁻¹ := by
    have h := hconj.symm.trans hconj2
    rw [hz2sq, mul_one] at h
    exact h
  exact (mul_eq_one_iff_eq_inv).mpr hseq

theorem subnormal_comm_ne_one {G : Type*} [Group G] {x g : G} (h : x * g ≠ g * x) :
    g * x * g⁻¹ * x⁻¹ ≠ 1 := by
  intro h1
  apply h
  exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp h1)).symm

lemma swap_comm_conj {G : Type*} [Group G] {y W : G} (hyy : y * y = 1)
    (h : y * W * y = W) : W * y = y * W := by
  have h2 : y * W = W * y := by
    calc y * W = y * W * (y * y) := by rw [hyy, mul_one]
      _ = (y * W * y) * y := by group
      _ = W * y := by rw [h]
  exact h2.symm

theorem szd_div_swap {G : Type*} [CommGroup G] {x y z u : G}
    (h : x * y⁻¹ = z * u⁻¹) : x * z⁻¹ = y * u⁻¹ := by
  calc x * z⁻¹ = (x * y⁻¹) * (y * u⁻¹) * (z * u⁻¹)⁻¹ := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel
    _ = (z * u⁻¹) * (y * u⁻¹) * (z * u⁻¹)⁻¹ := by rw [h]
    _ = y * u⁻¹ := by
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv]
        abel

lemma teNV_list_prod_single {M : Type*} [Group M] {α : Type} [DecidableEq α]
    {L : List α} (hL : L.Nodup) {a : α} (ha : a ∈ L) (x : M) :
    (L.map fun b => if b = a then x else 1).prod = x := by
  induction L with
  | nil => exact absurd ha (List.not_mem_nil)
  | cons b L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨hbL, hL⟩ := hL
    rw [List.map_cons, List.prod_cons]
    by_cases hba : b = a
    · rw [ite_eq_left hba]
      have hzero : ∀ c ∈ L, (if c = a then x else 1) = 1 := by
        intro c hc
        rw [ite_eq_right]
        intro h
        exact hbL (by rw [hba, ← h]; exact hc)
      rw [List.prod_eq_one (fun y hy => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        exact hzero c hc), mul_one]
    · rw [ite_eq_right hba]
      have haL : a ∈ L := by
        rcases List.mem_cons.1 ha with h | h
        · exact absurd h.symm hba
        · exact h
      rw [ih hL haL, one_mul]

theorem uc9r96_eq_one_of_conj_eq_mul {K : Type} [Group K] {u v w : K} {m n : ℕ}
    (h : u * v * u⁻¹ = v * w) (hwu : Commute w u) (hwv : Commute w v) (hm : Commute (u ^ m) v)
    (hn : v ^ n = 1) (hmn : m.Coprime n) : w = 1 := by
  have key : ∀ k : ℕ, u ^ k * v * (u ^ k)⁻¹ = v * w ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e1 : u * w ^ k * u⁻¹ = w ^ k := by
        rw [← (hwu.pow_left k).eq, mul_inv_cancel_right]
      calc u ^ (k + 1) * v * (u ^ (k + 1))⁻¹ = u * (u ^ k * v * (u ^ k)⁻¹) * u⁻¹ := by group
        _ = u * v * u⁻¹ * (u * w ^ k * u⁻¹) := by rw [ih]; group
        _ = v * w ^ (k + 1) := by rw [h, e1]; group
  have hwm : w ^ m = 1 := by
    have h1 := key m
    rw [hm.eq, mul_inv_cancel_right] at h1
    exact mul_left_cancel (h1.symm.trans (mul_one v).symm)
  have hwn : w ^ n = 1 := by
    have h1 : (v * w) ^ n = 1 := by
      rw [← h, conj_pow, hn, mul_one, mul_inv_cancel]
    rwa [hwv.symm.mul_pow, hn, one_mul] at h1
  have hd : orderOf w ∣ Nat.gcd m n :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hwm) (orderOf_dvd_of_pow_eq_one hwn)
  rwa [hmn.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hd

lemma w1369_s16h_pow_even {G : Type} [Group G] {y : G} (hy : y ^ 2 = 1) (m : ℕ) :
    y ^ (2 * m) = 1 := by
  rw [pow_mul, hy, one_pow]

theorem w16g_conj_pow_inv {G : Type*} [Group G] {z s₀ : G} (hzs : z * s₀ * z⁻¹ = s₀⁻¹)
    (k : ℕ) : z * s₀ ^ k * z⁻¹ = (s₀ ^ k)⁻¹ := by
  rw [← conj_pow, hzs, inv_pow]

lemma w183K3Quasi_comm_comm_mul {G : Type*} [Group G] {n x y : G}
    (hzx : (n * y * n⁻¹ * y⁻¹) * x = x * (n * y * n⁻¹ * y⁻¹)) :
    n * (x * y) * n⁻¹ * (x * y)⁻¹ = (n * x * n⁻¹ * x⁻¹) * (n * y * n⁻¹ * y⁻¹) := by
  have h : (n * x * n⁻¹ * x⁻¹) * (n * y * n⁻¹ * y⁻¹) * x
      = n * (x * y) * n⁻¹ * (x * y)⁻¹ * x := by
    calc (n * x * n⁻¹ * x⁻¹) * (n * y * n⁻¹ * y⁻¹) * x
        = (n * x * n⁻¹ * x⁻¹) * ((n * y * n⁻¹ * y⁻¹) * x) := by group
      _ = (n * x * n⁻¹ * x⁻¹) * (x * (n * y * n⁻¹ * y⁻¹)) := by rw [hzx]
      _ = n * x * n⁻¹ * (n * y * n⁻¹ * y⁻¹) := by group
      _ = n * (x * y) * n⁻¹ * (x * y)⁻¹ * x := by group
  exact (mul_right_cancel h).symm

theorem ye_commute_of_conj {G : Type*} [Group G] {t s : G} (ht : t * t = 1) (h : t * s * t = s) :
    Commute t s := by
  change t * s = s * t
  calc t * s = t * s * (t * t) := by rw [ht, mul_one]
    _ = s * t := by rw [← mul_assoc, h]

theorem z3_inv_conj {G : Type*} [Group G] {b : G} (hb : b ^ 2 = 1) (y : G) :
    b * (y⁻¹ * (b * y * b⁻¹)) * b⁻¹ = (y⁻¹ * (b * y * b⁻¹))⁻¹ := by
  have hbinv : b⁻¹ = b := by rw [inv_eq_iff_mul_eq_one, ← pow_two, hb]
  have hbb : b * b = 1 := by rw [← pow_two, hb]
  have h1 : (y⁻¹ * (b * y * b⁻¹))⁻¹ = b * y⁻¹ * b⁻¹ * y := by group
  have h2 : b * (y⁻¹ * (b * y * b⁻¹)) * b⁻¹ = b * y⁻¹ * b * y * b⁻¹ * b⁻¹ := by group
  rw [h1, h2, hbinv]
  rw [mul_assoc (b * y⁻¹ * b * y) b b, hbb, mul_one]

lemma z4j_mul_sq_of_comm {H : Type*} [Group H] {a b : H} (hab : a * b = b * a)
    (ha : a * a = 1) (hb : b * b = 1) : (a * b) * (a * b) = 1 := by
  calc (a * b) * (a * b) = a * (b * a) * b := by group
    _ = a * (a * b) * b := by rw [hab.symm]
    _ = (a * a) * (b * b) := by group
    _ = 1 := by rw [ha, hb, one_mul]

lemma zj_pow_add_fin {G : Type*} [Group G] (x : G) (hx : x * x = 1)
    (a a' : Fin 2) : x ^ (a : ℕ) * x ^ (a' : ℕ) = x ^ ((a + a' : Fin 2) : ℕ) := by
  rw [← pow_add, pow_eq_pow_mod (n := 2) ((a : ℕ) + (a' : ℕ))
      (by simpa [pow_two] using hx), ← Fin.val_add]

section

open Equiv
variable {G : Type} [Group G]

theorem comm_eq_one_iff' {a x : G} : a * x * a⁻¹ * x⁻¹ = 1 ↔ a * x = x * a := by
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

end

section

open Multiplicative Subgroup
variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem aux_eq {A B q₁ q₂ : G} (h : A * q₁ = B * q₂) :
    B⁻¹ * A = q₂ * q₁⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, h, inv_mul_cancel_left]

end

section

open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
lemma k18A_rho_sq {ρ : G} (hρ3 : ρ ^ 3 = 1) : ρ * ρ = ρ⁻¹ ∧ ρ⁻¹ * ρ⁻¹ = ρ := by
  have h : ρ * ρ * ρ = 1 := by simpa [pow_succ] using hρ3
  have h1 : ρ * ρ = ρ⁻¹ := eq_inv_of_mul_eq_one_left h
  refine ⟨h1, ?_⟩
  calc ρ⁻¹ * ρ⁻¹ = ρ⁻¹ * (ρ * ρ) := by rw [h1]
    _ = ρ := by group

end

section

open Subgroup
variable {G : Type} [Group G]

theorem conj_zpow_c {t t' : G} (ht : t * t = 1) (ht' : t' * t' = 1) (k : ℤ) :
    t * (t * t') ^ k * t⁻¹ = (t * t') ^ (-k) := by
  have hconj : t * (t * t') * t⁻¹ = (t * t')⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ht, inv_eq_of_mul_eq_one_right ht',
      ← mul_assoc, ht, one_mul]
  rw [← conj_zpow (a := t) (b := t * t') (i := k), hconj, inv_zpow']

theorem dewh2_mul_ne {x y : G} (hy : y ≠ 1) : x ≠ x * y := fun h =>
  hy (mul_left_cancel (h.symm.trans (mul_one x).symm))

theorem fzc_sy3_zpow_lt {x : G} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) (i : ℤ) :
    ∃ m : ℕ, m < n ∧ x ^ i = x ^ m := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hlt : i % n < n := Int.emod_lt_of_pos i hn'
  have hge : 0 ≤ i % n := Int.emod_nonneg i hn'.ne'
  refine ⟨(i % n).toNat, by omega, ?_⟩
  have h4 : x ^ (n : ℤ) = 1 := by rw [zpow_natCast, hx]
  have hi : i % n + n * (i / n) = i := by have := Int.mul_ediv_add_emod i n; omega
  have hnn : ((i % n).toNat : ℤ) = i % n := Int.toNat_of_nonneg hge
  calc x ^ i = x ^ (i % n + (n : ℤ) * (i / n)) := by rw [hi]
    _ = x ^ (i % n) := by rw [zpow_add, zpow_mul, h4, one_zpow, mul_one]
    _ = x ^ (i % n).toNat := by rw [← zpow_natCast, hnn]

lemma s11s_conj_zpow_inv {g z : G} (hg : g * g = 1) (hz : g * z * g = z⁻¹) (k : ℤ) :
    g * z ^ k * g = (z ^ k)⁻¹ := by
  have hg' : g⁻¹ = g := inv_eq_of_mul_eq_one_right hg
  have hz' : g * z * g⁻¹ = z⁻¹ := by rw [hg']; exact hz
  have h : g * z ^ k * g⁻¹ = (z ^ k)⁻¹ := by
    rw [← conj_zpow, hz', inv_zpow]
  rwa [hg'] at h

theorem s888_conj_inj {x a b : G} (h : x * a * x⁻¹ = x * b * x⁻¹) : a = b := by
  have := congrArg (fun y => x⁻¹ * y * x) h
  simpa [mul_assoc] using this

theorem sq_conj (a y : G) : (a * y * a⁻¹) ^ 2 = a * y ^ 2 * a⁻¹ := by
  simp only [pow_two]
  group

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem c23a_mul_comm_conj {t y g : G}
    (h : (g * t * g⁻¹) * (g * y * g⁻¹) = (g * y * g⁻¹) * (g * t * g⁻¹)) :
    t * y = y * t := by
  have h' : g * (t * y) * g⁻¹ = g * (y * t) * g⁻¹ := by
    calc g * (t * y) * g⁻¹ = (g * t * g⁻¹) * (g * y * g⁻¹) := by group
      _ = (g * y * g⁻¹) * (g * t * g⁻¹) := h
      _ = g * (y * t) * g⁻¹ := by group
  exact mul_left_cancel (mul_right_cancel h')

omit [Finite G] in
theorem commutator_mul_aux_7 {g h x : G}
    (hgb : g * (h * x * h⁻¹ * x⁻¹) = (h * x * h⁻¹ * x⁻¹) * g)
    (hab : (g * x * g⁻¹ * x⁻¹) * (h * x * h⁻¹ * x⁻¹) = (h * x * h⁻¹ * x⁻¹) * (g * x * g⁻¹ * x⁻¹)) :
    g * h * x * (g * h)⁻¹ * x⁻¹ = (g * x * g⁻¹ * x⁻¹) * (h * x * h⁻¹ * x⁻¹) :=
  calc g * h * x * (g * h)⁻¹ * x⁻¹
      = g * (h * x * h⁻¹ * x⁻¹) * x * g⁻¹ * x⁻¹ := by group
    _ = (h * x * h⁻¹ * x⁻¹) * g * x * g⁻¹ * x⁻¹ := by rw [hgb]
    _ = (h * x * h⁻¹ * x⁻¹) * (g * x * g⁻¹ * x⁻¹) := by group
    _ = (g * x * g⁻¹ * x⁻¹) * (h * x * h⁻¹ * x⁻¹) := hab.symm

omit [Finite G] in
lemma d_conj_three {g x : G} (hg : g ^ 3 = 1) :
    g * (g * (g * x * g⁻¹) * g⁻¹) * g⁻¹ = x := by
  have h : g * (g * (g * x * g⁻¹) * g⁻¹) * g⁻¹ =
      (g * (g * g)) * x * (g * (g * g))⁻¹ := by group
  rw [h, ← pow_three, hg]
  simp

omit [Finite G] in
lemma s16h_mb_f_pow {x e : G} {q : ℕ} (heq : e ^ q = 1) :
    (x * e * x⁻¹) ^ q = 1 := by
  have h : ((MulAut.conj x).toMonoidHom e) ^ q = 1 := by
    rw [← map_pow, heq, map_one]
  simpa using h

omit [Finite G] in
lemma sec32a_comm_inv_of_comm {l t : G} (h : l * t = t * l) : t * l⁻¹ = l⁻¹ * t := by
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h]
  group

omit [Finite G] in
lemma sq_three {a b c : G} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hab : a * b = b * a) (hac : a * c = c * a) (hbc : b * c = c * b) :
    (a * b * c) * (a * b * c) = 1 := by
  rw [show a * b * c = (a * b) * c from rfl, ← pow_two]
  have hcomm : Commute (a * b) c := (show Commute a c from hac).mul_left (show Commute b c from hbc)
  rw [hcomm.mul_pow, (show Commute a b from hab).mul_pow]
  simp only [pow_two, ha, hb, hc, mul_one]

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G] {tau : G}

end

section

open Subgroup
variable {G : Type} [Group G] {a : G} {b : G}

lemma ab_inv (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a) :
    (a * b)⁻¹ = a * b := by
  rw [mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb, hab.symm]

lemma klein_aab (ha : a * a = 1) : a * (a * b) = b := by
  rw [← mul_assoc, ha, one_mul]

end

section

open Subgroup
variable {G : Type} [Group G] {rho : G}

theorem r10_conj3 (h : rho * rho * rho = 1) (a : G) :
    rho * (rho * (rho * a * rho⁻¹) * rho⁻¹) * rho⁻¹ = a := by
  calc rho * (rho * (rho * a * rho⁻¹) * rho⁻¹) * rho⁻¹
      = (rho * rho * rho) * a * (rho * rho * rho)⁻¹ := by group
    _ = a := by rw [h]; group

end

section

open Subgroup
variable {X : Type} [Group X]

lemma comm_iff_commutator_eq_one {a b : X} :
    a * b = b * a ↔ a * b * a⁻¹ * b⁻¹ = 1 := by
  constructor
  · intro h
    rw [h]
    group
  · intro h
    calc
      a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
      _ = b * a := by rw [h, one_mul]

end

section

open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem inv_conj_of_inv {w a b : X} (hw : w⁻¹ = w) (h : w * a * w⁻¹ = b) : w⁻¹ * a * w = b := by
  rw [hw] at h ⊢
  exact h

end

section

open Subgroup Equiv
variable {G : Type*} [Group G]

theorem pow_inv_of_sq {u : G} (hu : u ^ 2 = 1) {e : ℕ} (he : e < 2) : (u ^ e)⁻¹ = u ^ e := by
  interval_cases e
  · simp
  · rw [pow_one, inv_eq_iff_mul_eq_one, ← pow_two, hu]

end

section

open Subgroup Module
variable {G : Type} [Group G]

theorem conj_eq_of_commutator_eq {a b v : G} (h : a * b * a⁻¹ * b⁻¹ = v) :
    a * b * a⁻¹ = v * b := by
  rw [← h]
  group

end

section

open scoped Pointwise
variable {G : Type} [Group G]

theorem conj_eq_iff_mul_eq {g y : G} : g * y * g⁻¹ = y ↔ g * y = y * g :=
  mul_inv_eq_iff_eq_mul

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_iff_conj {a u : G} : a * u = u * a ↔ a * u * a⁻¹ = u := by
  rw [mul_inv_eq_iff_eq_mul]

end

section

open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {tau : G}

omit [Finite G] in
lemma w4_conj_tau_eq_sq_mul_tau {a : G} (ha : tau * a * tau⁻¹ = a⁻¹) :
    a * tau * a⁻¹ = a ^ 2 * tau := by
  calc a * tau * a⁻¹
      = a * (tau * a⁻¹ * tau⁻¹) * tau := by group
    _ = a * (tau * a * tau⁻¹)⁻¹ * tau := by
          rw [show tau * a⁻¹ * tau⁻¹ = (tau * a * tau⁻¹)⁻¹ by group]
    _ = a * (a⁻¹)⁻¹ * tau := by rw [ha]
    _ = a ^ 2 * tau := by rw [inv_inv, pow_two]

end

section

open scoped Pointwise
variable {Γ : Type} [Group Γ] [Finite Γ] {t : Γ}

end

section

open scoped Pointwise commutatorElement
variable {G : Type u} [Group G]

theorem conj_inv_of_commute {a c y : G} (hc : a * c = c * a) (hy : a * y * a⁻¹ = y⁻¹) :
    a * (c * y * c⁻¹) * a⁻¹ = (c * y * c⁻¹)⁻¹ := by
  calc a * (c * y * c⁻¹) * a⁻¹ = (a * c) * y * (a * c)⁻¹ := by group
    _ = (c * a) * y * (c * a)⁻¹ := by rw [hc]
    _ = c * (a * y * a⁻¹) * c⁻¹ := by group
    _ = (c * y * c⁻¹)⁻¹ := by rw [hy]; group

theorem conj_mul_comm_of_commute {a c y : G} (hc : a * c = c * a) (hy : y * a = a * y) :
    c * y * c⁻¹ * a = a * (c * y * c⁻¹) := by
  have hc' : c⁻¹ * a * c = a := by rw [mul_assoc, hc]; group
  calc c * y * c⁻¹ * a = c * y * (c⁻¹ * a * c) * c⁻¹ := by group
    _ = c * (y * a) * c⁻¹ := by rw [hc']; group
    _ = c * (a * y) * c⁻¹ := by rw [hy]
    _ = (c * a) * y * c⁻¹ := by group
    _ = (a * c) * y * c⁻¹ := by rw [hc]
    _ = a * (c * y * c⁻¹) := by group

end

section

open scoped Pointwise symmDiff
variable {A : Type*} [CommGroup A] {z : A}

theorem pair_mul_mem (hzz : z * z = 1) {a b : A} (ha : a = 1 ∨ a = z) (hb : b = 1 ∨ b = z) :
    a * b = 1 ∨ a * b = z := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, hzz]

end

section

open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

omit [Finite G] hp in
theorem pow_eq_pow_mod' {g : G} (hg : g ^ p = 1) (a : ℕ) : g ^ a = g ^ (a % p) := by
  conv_lhs => rw [← Nat.mod_add_div a p, pow_add, pow_mul, hg, one_pow, mul_one]

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commute_conj_act {g h y : G} (hg : Commute g y) (hh : Commute h y) :
    Commute (g * h * g⁻¹) y :=
  (hg.mul_left hh).mul_left hg.inv_left

omit [Finite G] in
lemma fz59u_fix_conj {s r x : G} (hsr : s * r = r * s)
    (hsx : s * x * s⁻¹ = x) : s * (r * x * r⁻¹) * s⁻¹ = r * x * r⁻¹ := by
  have hsrinv : r⁻¹ * s⁻¹ = s⁻¹ * r⁻¹ := by
    have h := congrArg Inv.inv hsr
    simpa [mul_inv_rev] using h
  calc s * (r * x * r⁻¹) * s⁻¹
      = (s * r) * x * (r⁻¹ * s⁻¹) := by group
    _ = (r * s) * x * (s⁻¹ * r⁻¹) := by rw [hsr, hsrinv]
    _ = r * (s * x * s⁻¹) * r⁻¹ := by group
    _ = r * x * r⁻¹ := by rw [hsx]

omit [Finite G] in
lemma fzl_conj_comm {a b : G} (hab : a * b = b * a) (x : G) :
    a * (b * x * b⁻¹) * a⁻¹ = b * (a * x * a⁻¹) * b⁻¹ := by
  have hab' : b⁻¹ * a⁻¹ = a⁻¹ * b⁻¹ := by
    have := congrArg Inv.inv hab
    simpa [mul_inv_rev] using this
  calc a * (b * x * b⁻¹) * a⁻¹
      = (a * b) * x * (b⁻¹ * a⁻¹) := by group
    _ = (b * a) * x * (a⁻¹ * b⁻¹) := by rw [hab, hab']
    _ = b * (a * x * a⁻¹) * b⁻¹ := by group

end

section

open scoped commutatorElement
variable {G : Type} [Group G] {rho : G}

theorem rho_conj_inv (hrho : rho ^ 3 = 1) (w : G) :
    rho * (rho * w * rho⁻¹) * rho⁻¹ = rho⁻¹ * w * rho := by
  have h2 : rho ^ 2 = rho⁻¹ := by
    have h' : rho ^ 2 * rho = 1 := by rw [← pow_succ, hrho]
    exact mul_eq_one_iff_eq_inv.mp h'
  calc rho * (rho * w * rho⁻¹) * rho⁻¹
      = rho ^ 2 * w * (rho ^ 2)⁻¹ := by rw [pow_two]; group
    _ = rho⁻¹ * w * (rho⁻¹)⁻¹ := by rw [h2]
    _ = rho⁻¹ * w * rho := by group

end

section

open scoped commutatorElement
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
theorem q8d8_tt {t : K} (ht2 : t ^ 2 = 1) (w : K) : t * (t * w) = w := by
  rw [← mul_assoc, ← pow_two, ht2, one_mul]

end

section

open scoped commutatorElement
variable {X : Type*} [Group X]

lemma conj_sq_eq_of_pow_three {ρ : X} (hρ3 : ρ ^ 3 = 1) (x : X) :
    ρ * (ρ ^ 2 * x * (ρ ^ 2)⁻¹) * ρ⁻¹ = x := by
  have h3 : ρ * ρ * ρ = 1 := by
    rw [← pow_three']
    exact hρ3
  have h3inv : ρ⁻¹ * ρ⁻¹ * ρ⁻¹ = 1 := by
    rw [← pow_three', inv_pow, hρ3, inv_one]
  rw [pow_two, mul_inv_rev]
  calc ρ * (ρ * ρ * x * (ρ⁻¹ * ρ⁻¹)) * ρ⁻¹
      = (ρ * ρ * ρ) * x * (ρ⁻¹ * ρ⁻¹ * ρ⁻¹) := by group
    _ = x := by rw [h3, h3inv]; group

end

section

open scoped commutatorElement
variable {Γ : Type} [Group Γ] [Finite Γ]

end

section

variable {G : Type*} [Group G]

theorem commute_sq_of_conj {x d : G} (h : x * (x * d * x⁻¹) * x⁻¹ = d) :
    Commute (x ^ 2) d := by
  rw [sq]
  have e : x * x * d * (x * x)⁻¹ = x * (x * d * x⁻¹) * x⁻¹ := by group
  rw [h] at e
  exact mul_inv_eq_iff_eq_mul.1 e

theorem conj_mul_conj_eq3 (g x c : G) (hx : x * (g⁻¹ * c * g) = (g⁻¹ * c * g) * x) :
    (g * x)⁻¹ * c * (g * x) = g⁻¹ * c * g := by
  calc (g * x)⁻¹ * c * (g * x) = x⁻¹ * ((g⁻¹ * c * g) * x) := by group
    _ = x⁻¹ * (x * (g⁻¹ * c * g)) := by rw [hx]
    _ = g⁻¹ * c * g := by group

theorem conj_twice {u : G} (hu : u * u = 1) (g : G) :
    u⁻¹ * (u⁻¹ * g * u) * u = g := by
  rw [inv_eq_of_mul_eq_one_right hu]
  calc u * (u * g * u) * u = u * u * g * (u * u) := by group
    _ = g := by rw [hu, one_mul, mul_one]

theorem mul_self_eq_inv_of_pow_three {x : G} (hx : x ^ 3 = 1) : x * x = x⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pow_three']; exact hx)

theorem mul_zpow_of_inv {i j : G} (hji : j * i * j⁻¹ = i⁻¹) (c : ℤ) :
    j * i ^ c = i ^ (-c) * j := by
  have h : j * i ^ c * j⁻¹ = i ^ (-c) := by
    rw [← conj_zpow, hji, inv_zpow']
  exact mul_inv_eq_iff_eq_mul.mp h

theorem qdd_conj_injective {g a b : G} (h : g * a * g⁻¹ = g * b * g⁻¹) : a = b := by
  simpa using h

end

section

variable {G : Type*} [Group G] {a : G} {b : G}

theorem klein_e7 (hb : b * b = 1) : a * b * b = a := by rw [mul_assoc, hb, mul_one]

end

section

variable {G : Type} [Group G]

theorem commute_mul_conj {d r : G} (hd : d * d = 1)
    (hr : r * (d * r * d⁻¹) = (d * r * d⁻¹) * r) :
    d * (r * (d * r * d⁻¹)) = (r * (d * r * d⁻¹)) * d := by
  have hdi : d⁻¹ = d := inv_eq_of_mul_eq_one_right hd
  rw [hdi] at hr ⊢
  calc d * (r * (d * r * d)) = d * ((d * r * d) * r) := by rw [hr]
    _ = (d * d) * r * (d * r) := by group
    _ = r * (d * r) := by rw [hd, one_mul]
    _ = r * (d * r * (d * d)) := by rw [hd, mul_one]
    _ = (r * (d * r * d)) * d := by group

theorem conj_zpow_of_eq' {u y : G} {α : ℤ} (hyu : y * u * y⁻¹ = u ^ α) (k : ℤ) :
    y * u ^ k * y⁻¹ = (u ^ k) ^ α := by
  rw [← conj_zpow, hyu, ← zpow_mul, ← zpow_mul, mul_comm]

lemma fzrAux_conj_split (A B C X : G) :
    (A * B * C) * X * (A * B * C)⁻¹ = A * (B * (C * X * C⁻¹) * B⁻¹) * A⁻¹ := by
  group

theorem oneZ_inv {z a : G} (hz : z * z = 1) (ha : a = 1 ∨ a = z) : a⁻¹ = 1 ∨ a⁻¹ = z := by
  rcases ha with rfl | rfl
  · left; rw [inv_one]
  · right; exact inv_eq_of_mul_eq_one_right hz

lemma sec5b_conj_eq_of_comm {a x : G} (h : a * x = x * a) : x⁻¹ * a * x = a := by
  rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel, one_mul]

lemma weyl_mul_self {a b : G} (ha : a * a = 1) (hb : b * b = 1) :
    (a * b * a) * (a * b * a) = 1 := by
  calc (a * b * a) * (a * b * a) = a * (b * (a * a) * b) * a := by group
    _ = a * (b * b) * a := by rw [ha, mul_one]
    _ = a * a := by rw [hb, mul_one]
    _ = 1 := ha

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem conj_to_mul {r x y : G} (h : r * x * r⁻¹ = y) : r * x = y * r := by
  rw [← h]; group

omit [Finite G] in
theorem e18b_comm_of_one_or {z x y : G} (hx : x = 1 ∨ x = z) (hy : y = 1 ∨ y = z) :
    x * y = y * x := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

omit [Finite G] in
theorem endU_comm_identity {x a bb : G} (h : x * bb = bb * x) :
    x * (a * bb) * x⁻¹ * (a * bb)⁻¹ = x * a * x⁻¹ * a⁻¹ := by
  have hbx : bb * x⁻¹ = x⁻¹ * bb := by
    calc bb * x⁻¹ = x⁻¹ * (x * bb) * x⁻¹ := by group
      _ = x⁻¹ * (bb * x) * x⁻¹ := by rw [h]
      _ = x⁻¹ * bb := by group
  calc x * (a * bb) * x⁻¹ * (a * bb)⁻¹ = x * a * (bb * x⁻¹) * bb⁻¹ * a⁻¹ := by group
    _ = x * a * (x⁻¹ * bb) * bb⁻¹ * a⁻¹ := by rw [hbx]
    _ = x * a * x⁻¹ * a⁻¹ := by group

omit [Finite G] in
theorem z_pow_eq_one_of_dvd {a : G} {n N : ℕ} (ha : a ^ n = 1) (h : n ∣ N) : a ^ N = 1 := by
  obtain ⟨c, rfl⟩ := h
  rw [pow_mul, ha, one_pow]

end

section

variable {X : Type} [Group X]

theorem rl_sq_inv {x y : X} (h : x * x = y * y) : x * x * y⁻¹ * y⁻¹ = 1 := by
  rw [show x * x * y⁻¹ * y⁻¹ = (x * x) * (y * y)⁻¹ by group, h, mul_inv_cancel]

end

section

variable {X : Type} [Group X] {a : X} {b : X}

theorem klein_bab (hb : b * b = 1) (hc : a * b = b * a) : b * (a * b) = a := by
  rw [← mul_assoc, ← hc, mul_assoc, hb, mul_one]

end

end

end CFSG

end

namespace CFSG.Quasithin
variable {U : Type} [CommGroup U] [Finite U] (hU : ∀ u : U, u ^ 2 = 1) {a : MulAut U} (ha3 : a ^ 3 = 1) (hfix : ∀ u : U, a u = u → u = 1)

omit [Finite U] in
include hU ha3 hfix in
public theorem S3mod_a_sq (u : U) : (a ^ 2) u = u * a u := by
  have e1 : a ((a ^ 2) u) = u := by
    have h3 : a * a ^ 2 = 1 := by rw [← pow_succ']; exact ha3
    have := congrArg (fun g : MulAut U => g u) h3
    simpa using this
  have e2 : a (a u) = (a ^ 2) u := by rw [pow_two]; rfl
  have h1 : u * a u * (a ^ 2) u = 1 := by
    apply hfix
    rw [map_mul, map_mul, e1, e2]
    ac_rfl
  have h2 : (a ^ 2) u = (u * a u)⁻¹ := eq_inv_of_mul_eq_one_right h1
  rw [h2, inv_eq_self_of hU]

end CFSG.Quasithin

namespace CFSG.RankThree.PartTwo.KFacts

public theorem ks12N_cube_eq_one {X : Type} [Group X] {a g z : X}
    (hcen : ∀ h : X, h * a ^ 3 = a ^ 3 * h) (hz : ∀ h : X, h * z = z * h) (hz3 : z ^ 3 = 1)
    (hA3 : (a ^ 3) ^ 3 = 1) (ha : g * a * g⁻¹ = a⁻¹ * z) : a ^ 3 = 1 := by
  have hc : Commute a⁻¹ z := hz a⁻¹
  have h1 : g * a ^ 3 * g⁻¹ = (a ^ 3)⁻¹ := by
    rw [← conj_pow, ha, hc.mul_pow, hz3, mul_one, inv_pow]
  have h2 : g * a ^ 3 * g⁻¹ = a ^ 3 := by
    rw [hcen g, mul_assoc, mul_inv_cancel, mul_one]
  have h3 : a ^ 3 * a ^ 3 = 1 := by
    calc a ^ 3 * a ^ 3 = a ^ 3 * (g * a ^ 3 * g⁻¹) := by rw [h2]
      _ = a ^ 3 * (a ^ 3)⁻¹ := by rw [h1]
      _ = 1 := mul_inv_cancel _
  exact eq_one_of_mul_self_of_pow_three h3 hA3

end CFSG.RankThree.PartTwo.KFacts

namespace CFSG.RankThree.PartTwo.KFacts

public theorem ks12N_commutator_eq_one {X : Type} [Group X] {a b c g z₁ z₂ : X}
    (hcen : ∀ h : X, h * c = c * h) (hz₁ : ∀ h : X, h * z₁ = z₁ * h)
    (hz₂ : ∀ h : X, h * z₂ = z₂ * h) (hc3 : c ^ 3 = 1) (hc : b * a = a * b * c)
    (ha : g * a * g⁻¹ = a⁻¹ * z₁) (hb : g * b * g⁻¹ = b * z₂) : c = 1 := by
  have hgc : g * c * g⁻¹ = c := by
    rw [hcen g, mul_assoc, mul_inv_cancel, mul_one]
  have hconj : (b * z₂) * (a⁻¹ * z₁) = (a⁻¹ * z₁) * (b * z₂) * c := by
    calc (b * z₂) * (a⁻¹ * z₁) = (g * b * g⁻¹) * (g * a * g⁻¹) := by rw [hb, ha]
      _ = g * (b * a) * g⁻¹ := by group
      _ = g * (a * b * c) * g⁻¹ := by rw [hc]
      _ = (g * a * g⁻¹) * (g * b * g⁻¹) * (g * c * g⁻¹) := by group
      _ = (a⁻¹ * z₁) * (b * z₂) * c := by rw [ha, hb, hgc]
  have hL : (b * z₂) * (a⁻¹ * z₁) = b * a⁻¹ * (z₁ * z₂) := by
    calc (b * z₂) * (a⁻¹ * z₁) = b * (z₂ * a⁻¹) * z₁ := by group
      _ = b * (a⁻¹ * z₂) * z₁ := by rw [← hz₂ a⁻¹]
      _ = b * a⁻¹ * (z₂ * z₁) := by group
      _ = b * a⁻¹ * (z₁ * z₂) := by rw [hz₁ z₂]
  have hR : (a⁻¹ * z₁) * (b * z₂) = a⁻¹ * b * (z₁ * z₂) := by
    calc (a⁻¹ * z₁) * (b * z₂) = a⁻¹ * (z₁ * b) * z₂ := by group
      _ = a⁻¹ * (b * z₁) * z₂ := by rw [hz₁ b]
      _ = a⁻¹ * b * (z₁ * z₂) := by group
  rw [hL, hR] at hconj
  have hcancel : b * a⁻¹ = a⁻¹ * b * c := by
    apply mul_right_cancel (b := z₁ * z₂)
    calc b * a⁻¹ * (z₁ * z₂) = a⁻¹ * b * (z₁ * z₂) * c := hconj
      _ = a⁻¹ * b * ((z₁ * z₂) * c) := by group
      _ = a⁻¹ * b * (c * (z₁ * z₂)) := by rw [hcen (z₁ * z₂)]
      _ = a⁻¹ * b * c * (z₁ * z₂) := by group
  have hW : c = b⁻¹ * a * b * a⁻¹ := by
    calc c = (a⁻¹ * b)⁻¹ * (a⁻¹ * b * c) := by group
      _ = (a⁻¹ * b)⁻¹ * (b * a⁻¹) := by rw [← hcancel]
      _ = b⁻¹ * a * b * a⁻¹ := by group
  have hcinv : c⁻¹ = c := by
    calc c⁻¹ = (b * a)⁻¹ * (a * b) := by rw [hc]; group
      _ = a⁻¹ * (b⁻¹ * a * b * a⁻¹) * a := by group
      _ = a⁻¹ * c * a := by rw [hW]
      _ = c := by rw [hcen a⁻¹]; group
  have hsq : c * c = 1 := by
    calc c * c = c * c⁻¹ := by rw [hcinv]
      _ = 1 := mul_inv_cancel c
  exact eq_one_of_mul_self_of_pow_three hsq hc3

end CFSG.RankThree.PartTwo.KFacts

namespace CFSG.OddStandard.SmallF3.Omega
variable {G : Type} [Group G]

public theorem sec11c_dih_conj' {t t' : G} (ht : t * t = 1) (ht' : t' * t' = 1) (k : ℤ) :
    t * (t * t') ^ k * t = (t * t') ^ (-k) := by
  have h := conj_zpow_c ht ht' k
  rwa [inv_eq_of_mul_eq_one_right ht] at h

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public lemma s16h_pow_odd {G : Type} [Group G] {y : G} (hy : y ^ 2 = 1) (m : ℕ) :
    y ^ (2 * m + 1) = y := by
  rw [pow_succ, w1369_s16h_pow_even hy, one_mul]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9

public theorem mk_mul_mk_comm {K : Type} [Group K] {N O T : Subgroup K} [O.Normal]
    (hT : ∀ y ∈ T, ∀ i ∈ N, y * i * y⁻¹ * i⁻¹ ∈ O) {x a : K} {m : ℕ} (hx : x ∈ T) (ha : a ∈ T)
    (hxm : x ^ m ∈ N) (ha7 : a ^ 7 = 1) (hm : m.Coprime 7) (hj : a⁻¹ * (x * a * x⁻¹) ∈ N) :
    QuotientGroup.mk' O a * QuotientGroup.mk' O x =
      QuotientGroup.mk' O x * QuotientGroup.mk' O a := by
  have hc : ∀ y ∈ T, ∀ i ∈ N, Commute (QuotientGroup.mk' O i) (QuotientGroup.mk' O y) := by
    intro y hy i hi
    have h1 : y * i * y⁻¹ * i⁻¹ ∈ (QuotientGroup.mk' O).ker := by
      rw [QuotientGroup.ker_mk']
      exact hT y hy i hi
    rw [MonoidHom.mem_ker] at h1
    simp only [map_mul, map_inv] at h1
    exact (mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 h1)).symm
  have hw := uc9r96_eq_one_of_conj_eq_mul (u := QuotientGroup.mk' O x) (v := QuotientGroup.mk' O a)
    (w := QuotientGroup.mk' O (a⁻¹ * (x * a * x⁻¹))) (m := m) (n := 7)
    (by simp only [map_mul, map_inv]; group) (hc x hx _ hj) (hc a ha _ hj)
    (by rw [← map_pow]; exact hc a ha _ hxm) (by rw [← map_pow, ha7, map_one]) hm
  simp only [map_mul, map_inv] at hw
  exact eq_mul_inv_iff_mul_eq.1 (inv_mul_eq_one.1 hw)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9

namespace CFSG.RankThree.PartOne.NF7J
variable {M : Type*} [Group M]

public theorem indep_eq {e f : M} (he3 : e ^ 3 = 1) (hf3 : f ^ 3 = 1) {a b a' b' : ℤ}
    (ha : (3 : ℤ) ∣ a - a') (hb : (3 : ℤ) ∣ b - b') : e ^ a * f ^ b = e ^ a' * f ^ b' := by
  rw [zpow_eq_zpow_of_dvd he3 ha, zpow_eq_zpow_of_dvd hf3 hb]

end CFSG.RankThree.PartOne.NF7J

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem zpow_pow_eq_one {a : G} {n N : ℕ} (i : ℤ) (ha : a ^ n = 1) (h : n ∣ N) :
    (a ^ i) ^ N = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, z_pow_eq_one_of_dvd ha h,
    one_zpow]

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.GH74.GLS.Stage1.Main
open scoped commutatorElement Pointwise
variable {X : Type} [Group X] {z' : X}

public theorem mem_pair_mul (hz2 : z' * z' = 1) {a b : X} (ha : a = 1 ∨ a = z') (hb : b = 1 ∨ b = z') :
    a * b = 1 ∨ a * b = z' := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left
    simp
  · right
    simp
  · right
    simp
  · left
    exact hz2

end CFSG.GH74.GLS.Stage1.Main

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem prod_pow_eq_one {x u k : G} {m : ℕ} (i : ℤ) (hx : x ^ 3 = 1) (hu : u ^ m = 1)
    (hk : k ^ 3 = 1) (hxu : x * u = u * x) (hxk : x * k = k * x) (huk : u * k = k * u) :
    (x ^ i * u * k) ^ (3 * m) = 1 := by
  have h1 : Commute (x ^ i) u := (show Commute x u from hxu).zpow_left i
  have h2 : Commute (x ^ i) k := (show Commute x k from hxk).zpow_left i
  have h3 : Commute u k := huk
  rw [(h2.mul_left h3 : Commute (x ^ i * u) k).mul_pow, h1.mul_pow,
    zpow_pow_eq_one i hx (dvd_mul_right 3 m), one_mul,
    z_pow_eq_one_of_dvd hu (dvd_mul_left m 3), z_pow_eq_one_of_dvd hk (dvd_mul_right 3 m), mul_one]

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.KC.MinusSecondKind
variable {G : Type*} [Group G]

public theorem comm_of {x y : G} (hx : x * x = 1) (h : x * y * x = y) : x * y = y * x := by
  calc x * y = x * y * x * x := by rw [mul_assoc (x * y), hx, mul_one]
    _ = y * x := by rw [h]

end CFSG.KC.MinusSecondKind
