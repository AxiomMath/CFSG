module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Zero
public import Init.SimpLemmas
public import TauCeti.GroupTheory.Commutator.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Commutator`

Lemmas about notions from `Mathlib.Algebra.Group.Commutator` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open scoped commutatorElement in
theorem comm_central_mul {G : Type*} [Group G] (a b k : G) (hk : ∀ g, g * k = k * g) :
    ⁅a, b * k⁆ = ⁅a, b⁆ := by
  have h : k * a⁻¹ * k⁻¹ = a⁻¹ := by
    rw [← hk a⁻¹]
    group
  calc ⁅a, b * k⁆ = a * b * (k * a⁻¹ * k⁻¹) * b⁻¹ := by
        rw [commutatorElement_def]
        group
    _ = ⁅a, b⁆ := by rw [h, commutatorElement_def]

open scoped commutatorElement in
theorem comm_mul_comm {D : Type*} [Group D] {k₁ k₂ z₁ z₂ : D}
    (h₁₂ : z₁ * k₂ = k₂ * z₁) (h₂₁ : z₂ * k₁ = k₁ * z₂) (hz : z₁ * z₂ = z₂ * z₁) :
    ⁅k₁ * z₁, k₂ * z₂⁆ = ⁅k₁, k₂⁆ := by
  have e : z₂ * k₁⁻¹ = k₁⁻¹ * z₂ := (show Commute z₂ k₁ from h₂₁).inv_right
  simp only [commutatorElement_def, mul_inv_rev]
  calc k₁ * z₁ * (k₂ * z₂) * (z₁⁻¹ * k₁⁻¹) * (z₂⁻¹ * k₂⁻¹)
      = k₁ * (z₁ * k₂) * z₂ * z₁⁻¹ * k₁⁻¹ * z₂⁻¹ * k₂⁻¹ := by group
    _ = k₁ * k₂ * (z₁ * z₂) * z₁⁻¹ * k₁⁻¹ * z₂⁻¹ * k₂⁻¹ := by rw [h₁₂]; group
    _ = k₁ * k₂ * (z₂ * k₁⁻¹) * z₂⁻¹ * k₂⁻¹ := by rw [hz]; group
    _ = k₁ * k₂ * k₁⁻¹ * k₂⁻¹ := by rw [e]; group

open scoped commutatorElement in
theorem comm_of_mul_eq {G : Type*} [Group G] {h x t : G} (e : h * x = t * x * h) :
    ⁅h, x⁆ = t := by
  rw [commutatorElement_def, e]
  group

open scoped commutatorElement in
theorem commutatorElement_central_mul_central {G : Type*} [Group G] {a b z w : G}
    (hza : Commute z a) (hzb : Commute z b) (hzw : Commute z w) (hwa : Commute w a)
    (hwb : Commute w b) : ⁅z * a, w * b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  have e1 : z * a * (w * b) * (z * a)⁻¹ * (w * b)⁻¹ =
      z * (a * w * b * a⁻¹) * z⁻¹ * (b⁻¹ * w⁻¹) := by group
  have hz : Commute z (a * w * b * a⁻¹) :=
    ((hza.mul_right hzw).mul_right hzb).mul_right hza.inv_right
  have hw : Commute w (a * b * a⁻¹ * b⁻¹) :=
    ((hwa.mul_right hwb).mul_right hwa.inv_right).mul_right hwb.inv_right
  have e2 : a * w * b * a⁻¹ * (b⁻¹ * w⁻¹) = w * (a * b * a⁻¹ * b⁻¹) * w⁻¹ := by
    have : a * w * b * a⁻¹ * (b⁻¹ * w⁻¹) = (a * w) * (b * a⁻¹ * b⁻¹) * w⁻¹ := by group
    rw [this, ← hwa.eq]
    group
  rw [e1, hz.eq, mul_inv_cancel_right, e2, hw.eq, mul_inv_cancel_right]

open scoped commutatorElement in
theorem commutatorElement_central_mul_left_ch615 {P : Type*} [Group P] {f u v : P}
    (hf : ∀ k : P, f * k = k * f) : ⁅f * u, v⁆ = ⁅u, v⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  calc f * u * v * (f * u)⁻¹ * v⁻¹ = f * (u * v * u⁻¹) * f⁻¹ * v⁻¹ := by group
    _ = u * v * u⁻¹ * v⁻¹ := by rw [hf (u * v * u⁻¹), mul_inv_cancel_right]

open scoped commutatorElement in
theorem commutatorElement_mul_central_central {G : Type*} [Group G] {a b k₁ k₂ : G}
    (h₁ : ∀ g, k₁ * g = g * k₁) (h₂ : ∀ g, k₂ * g = g * k₂) : ⁅a * k₁, b * k₂⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
  calc a * k₁ * (b * k₂) * (k₁⁻¹ * a⁻¹) * (k₂⁻¹ * b⁻¹)
      = a * (k₁ * b) * (k₂ * (k₁⁻¹ * a⁻¹)) * k₂⁻¹ * b⁻¹ := by simp only [mul_assoc]
    _ = a * (b * k₁) * (k₁⁻¹ * a⁻¹ * k₂) * k₂⁻¹ * b⁻¹ := by rw [h₁ b, h₂ (k₁⁻¹ * a⁻¹)]
    _ = a * b * a⁻¹ * b⁻¹ := by group

open scoped commutatorElement in
theorem commutatorElement_mul_central_right {C : Type*} [Group C] {a b z : C}
    (hz : ∀ h : C, z * h = h * z) : ⁅a, b * z⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  calc a * (b * z) * a⁻¹ * (b * z)⁻¹ = a * b * (z * a⁻¹) * z⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * z) * z⁻¹ * b⁻¹ := by rw [hz a⁻¹]
    _ = a * b * a⁻¹ * b⁻¹ := by group

open scoped commutatorElement in
theorem commutatorElement_mul_left {G : Type*} [Group G] {t a v : G}
    (ha : Commute t a) (hv : Commute t v) : ⁅t * a, v⁆ = ⁅a, v⁆ := by
  have hc : Commute t (a * v * a⁻¹) := (ha.mul_right hv).mul_right ha.inv_right
  simp only [commutatorElement_def, mul_inv_rev]
  calc t * a * v * (a⁻¹ * t⁻¹) * v⁻¹ = t * (a * v * a⁻¹) * t⁻¹ * v⁻¹ := by group
    _ = (a * v * a⁻¹) * t * t⁻¹ * v⁻¹ := by rw [hc.eq]
    _ = a * v * a⁻¹ * v⁻¹ := by group

open scoped commutatorElement in
theorem commutatorElement_mul_left_central {G : Type*} [Group G] {x y z₁ z₂ : G}
    (h1x : Commute z₁ x) (h1y : Commute z₁ y) (h2x : Commute z₂ x) (h2y : Commute z₂ y)
    (h12 : Commute z₁ z₂) : ⁅z₁ * x, z₂ * y⁆ = ⁅x, y⁆ := by
  have hA : Commute z₁ (x * z₂ * y * x⁻¹) :=
    ((h1x.mul_right h12).mul_right h1y).mul_right h1x.inv_right
  have hB : Commute z₂ (y * x⁻¹ * y⁻¹) := (h2y.mul_right h2x.inv_right).mul_right h2y.inv_right
  calc ⁅z₁ * x, z₂ * y⁆ = (z₁ * (x * z₂ * y * x⁻¹) * z₁⁻¹) * y⁻¹ * z₂⁻¹ := by
        rw [commutatorElement_def]; group
    _ = x * (z₂ * (y * x⁻¹ * y⁻¹) * z₂⁻¹) := by rw [hA.eq, mul_inv_cancel_right]; group
    _ = ⁅x, y⁆ := by rw [hB.eq, mul_inv_cancel_right, commutatorElement_def]; group

open scoped commutatorElement in
theorem commutatorElement_mul_left_of_comm {G : Type*} [Group G] {g a h : G}
    (hc : g * ⁅a, h⁆ = ⁅a, h⁆ * g) : ⁅g * a, h⁆ = ⁅a, h⁆ * ⁅g, h⁆ := by
  calc ⁅g * a, h⁆ = g * ⁅a, h⁆ * h * g⁻¹ * h⁻¹ := by simp only [commutatorElement_def]; group
    _ = ⁅a, h⁆ * g * h * g⁻¹ * h⁻¹ := by rw [hc]
    _ = ⁅a, h⁆ * ⁅g, h⁆ := by simp only [commutatorElement_def]; group

open scoped commutatorElement in
theorem commutatorElement_mul_left_of_commute {Γ : Type*} [Group Γ] {u c e : Γ}
    (hce : c * e = e * c) : ⁅u * c, e⁆ = ⁅u, e⁆ := by
  simp only [commutatorElement_def, mul_inv_rev]
  calc u * c * e * (c⁻¹ * u⁻¹) * e⁻¹ = u * (c * e * c⁻¹) * u⁻¹ * e⁻¹ := by group
    _ = u * e * u⁻¹ * e⁻¹ := by rw [hce, mul_inv_cancel_right]

open scoped commutatorElement in
theorem commutatorElement_mul_mul {G : Type*} [Group G] {j j' v v' : G}
    (h1 : Commute v j') (h2 : Commute v v') (h3 : Commute v' j) :
    ⁅j * v, j' * v'⁆ = ⁅j, j'⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  calc j * v * (j' * v') * (j * v)⁻¹ * (j' * v')⁻¹ =
      j * (v * j') * v' * v⁻¹ * j⁻¹ * v'⁻¹ * j'⁻¹ := by group
    _ = j * j' * (v * v') * v⁻¹ * j⁻¹ * v'⁻¹ * j'⁻¹ := by rw [h1.eq]; group
    _ = j * j' * (v' * j⁻¹) * v'⁻¹ * j'⁻¹ := by rw [h2.eq]; group
    _ = j * j' * j⁻¹ * j'⁻¹ := by rw [h3.inv_right.eq]; group

open scoped Pointwise commutatorElement in
theorem commutatorElement_mul_mul' {G : Type*} [Group G] {x y s₁ s₂ : G} (h1 : Commute x s₁)
    (h2 : Commute x y) (h3 : Commute x s₂) (h4 : Commute y s₁) (h5 : Commute y s₂) :
    ⁅x * s₁, y * s₂⁆ = ⁅s₁, s₂⁆ := by
  have hx : Commute x (s₁ * y * s₂ * s₁⁻¹) :=
    ((h1.mul_right h2).mul_right h3).mul_right h1.inv_right
  have hy : Commute y (s₂ * s₁⁻¹ * s₂⁻¹) := (h5.mul_right h4.inv_right).mul_right h5.inv_right
  calc ⁅x * s₁, y * s₂⁆ = x * (s₁ * y * s₂ * s₁⁻¹) * x⁻¹ * (s₂⁻¹ * y⁻¹) := by
        rw [commutatorElement_def]; group
    _ = (s₁ * y * s₂ * s₁⁻¹) * (s₂⁻¹ * y⁻¹) := by rw [hx.eq, mul_inv_cancel_right]
    _ = s₁ * (y * (s₂ * s₁⁻¹ * s₂⁻¹)) * y⁻¹ := by group
    _ = s₁ * ((s₂ * s₁⁻¹ * s₂⁻¹) * y) * y⁻¹ := by rw [hy.eq]
    _ = ⁅s₁, s₂⁆ := by rw [commutatorElement_def]; group

open scoped commutatorElement Pointwise in
theorem commutatorElement_mul_mul_eq {G : Type*} [Group G] {a b c d : G}
    (hcb : c * b = b * c) (hcd : c * d = d * c) (hda : d * a = a * d) :
    ⁅a * c, b * d⁆ = ⁅a, b⁆ := by
  have hda' : d * a⁻¹ = a⁻¹ * d := (Commute.inv_right (hda : Commute d a)).eq
  calc ⁅a * c, b * d⁆ = a * (c * b) * d * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by
        rw [commutatorElement_def]; group
    _ = a * b * (c * d) * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by rw [hcb]; group
    _ = a * b * (d * a⁻¹) * d⁻¹ * b⁻¹ := by rw [hcd]; group
    _ = ⁅a, b⁆ := by rw [hda', commutatorElement_def]; group

open scoped commutatorElement in
theorem commutatorElement_mul_mul_eq_mul {G : Type*} [Group G] {x₁ y₁ x₂ y₂ : G}
    (h1 : Commute x₁ x₂) (h2 : Commute x₁ y₂) (h3 : Commute y₁ x₂) (h4 : Commute y₁ y₂) :
    ⁅x₁ * x₂, y₁ * y₂⁆ = ⁅x₁, y₁⁆ * ⁅x₂, y₂⁆ := by
  simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
  rw [h3.symm.left_comm, h1.symm.inv_inv.left_comm, h2.symm.inv_right.left_comm,
    h1.symm.inv_right.left_comm, h4.symm.inv_inv.eq, h3.symm.inv_inv.left_comm,
    h4.symm.inv_right.left_comm, h3.symm.inv_right.left_comm]

open scoped commutatorElement in
theorem commutatorElement_mul_mul_of_commute {G : Type*} [Group G] {c d k k' : G} (hck : Commute c k)
    (hck' : Commute c k') (hdk : Commute d k) (hdk' : Commute d k') (hcd : Commute c d) :
    ⁅c * k, d * k'⁆ = ⁅k, k'⁆ := by
  have h1 : Commute c (k * (d * k') * k⁻¹) :=
    ((hck.mul_right (hcd.mul_right hck')).mul_right hck.inv_right)
  have h2 : Commute d (k * k' * k⁻¹ * k'⁻¹) :=
    ((hdk.mul_right hdk').mul_right hdk.inv_right).mul_right hdk'.inv_right
  calc ⁅c * k, d * k'⁆ = c * (k * (d * k') * k⁻¹) * c⁻¹ * (d * k')⁻¹ := by
        simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
    _ = k * (d * k') * k⁻¹ * (d * k')⁻¹ := by rw [h1.eq, mul_inv_cancel_right]
    _ = d * (k * k' * k⁻¹ * k'⁻¹) * d⁻¹ := by
        rw [show k * (d * k') = d * (k * k') by rw [← mul_assoc, hdk.eq.symm, mul_assoc]]
        group
    _ = ⁅k, k'⁆ := by rw [h2.eq, mul_inv_cancel_right, commutatorElement_def]

open scoped commutatorElement in
set_option linter.unusedSectionVars false in
theorem commutatorElement_mul_of_central {G : Type*} [Group G] (c1 c2 z1 z2 : G) (h1 : ∀ g, g * z1 = z1 * g)
    (h2 : ∀ g, g * z2 = z2 * g) : ⁅c1 * z1, c2 * z2⁆ = ⁅c1, c2⁆ := by
  have hz1 : ∀ g, z1 * g * z1⁻¹ = g := fun g => by rw [← h1 g, mul_inv_cancel_right]
  have hz2 : ∀ g, z2 * g * z2⁻¹ = g := fun g => by rw [← h2 g, mul_inv_cancel_right]
  simp only [commutatorElement_def]
  calc c1 * z1 * (c2 * z2) * (c1 * z1)⁻¹ * (c2 * z2)⁻¹
      = c1 * (z1 * (c2 * z2) * z1⁻¹) * c1⁻¹ * (c2 * z2)⁻¹ := by group
    _ = c1 * (c2 * z2) * c1⁻¹ * (c2 * z2)⁻¹ := by rw [hz1]
    _ = c1 * c2 * (z2 * c1⁻¹ * z2⁻¹) * c2⁻¹ := by group
    _ = c1 * c2 * c1⁻¹ * c2⁻¹ := by rw [hz2]

open scoped commutatorElement in
theorem commutatorElement_mul_right {G : Type*} [Group G] {t u b : G}
    (hu : Commute t u) (hb : Commute t b) : ⁅u, t * b⁆ = ⁅u, b⁆ := by
  have hc : Commute t (u * b * u⁻¹ * b⁻¹) :=
    (((hu.mul_right hb).mul_right hu.inv_right).mul_right hb.inv_right)
  simp only [commutatorElement_def, mul_inv_rev]
  calc u * (t * b) * u⁻¹ * (b⁻¹ * t⁻¹) = (u * t) * b * u⁻¹ * b⁻¹ * t⁻¹ := by group
    _ = (t * u) * b * u⁻¹ * b⁻¹ * t⁻¹ := by rw [hu.eq]
    _ = t * (u * b * u⁻¹ * b⁻¹) * t⁻¹ := by group
    _ = (u * b * u⁻¹ * b⁻¹) * t * t⁻¹ := by rw [hc.eq]
    _ = u * b * u⁻¹ * b⁻¹ := by group

open scoped commutatorElement in
theorem commutator_central_mul_left {G : Type*} [Group G] {k : G} (hk : ∀ g, g * k = k * g)
    (a b : G) : ⁅k * a, b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul]
  have h1 : ⁅k, b⁆ = 1 := (show Commute k b from (hk b).symm).commutator_eq
  rw [h1, mul_one, (hk _).symm, mul_inv_cancel_right]

open scoped commutatorElement in
theorem commutator_central_mul_right {G : Type*} [Group G] {k : G} (hk : ∀ g, g * k = k * g)
    (a b : G) : ⁅a, k * b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  have h1 : ⁅a, k⁆ = 1 := (show Commute a k from hk a).commutator_eq
  rw [h1, one_mul, (hk _).symm, mul_inv_cancel_right]

open scoped commutatorElement in
theorem commutator_central_mul_right' {G : Type*} [Group G] {z a b : G} (hz : ∀ y, z * y = y * z) :
    ⁅a, z * b⁆ = ⁅a, b⁆ := by
  simp only [commutatorElement_def, _root_.mul_inv_rev]
  calc a * (z * b) * a⁻¹ * (b⁻¹ * z⁻¹) = (a * z) * b * a⁻¹ * (b⁻¹ * z⁻¹) := by group
    _ = (z * a) * b * a⁻¹ * (b⁻¹ * z⁻¹) := by rw [← hz a]
    _ = z * (a * b * a⁻¹ * b⁻¹) * z⁻¹ := by group
    _ = (a * b * a⁻¹ * b⁻¹) * z * z⁻¹ := by rw [hz (a * b * a⁻¹ * b⁻¹)]
    _ = a * b * a⁻¹ * b⁻¹ := by group

open scoped commutatorElement in
theorem commutator_eq_of_comm {X : Type} [Group X] {u u' l l' : X} (h1 : u * l = l * u)
    (h2 : u * l' = l' * u) (h3 : u' * l = l * u') (h4 : u' * l' = l' * u') (h5 : u * u' = u' * u) :
    ⁅u * l, u' * l'⁆ = ⁅l, l'⁆ := by
  have e1 : u * l * (u' * l') = l * l' * (u * u') := by
    calc u * l * (u' * l') = l * (u * u') * l' := by rw [h1]; group
      _ = l * (u * (u' * l')) := by group
      _ = l * (u * (l' * u')) := by rw [h4]
      _ = l * ((u * l') * u') := by group
      _ = l * ((l' * u) * u') := by rw [h2]
      _ = l * l' * (u * u') := by group
  have e2 : u' * l' * (u * l) = l' * l * (u * u') := by
    calc u' * l' * (u * l) = l' * (u' * u) * l := by rw [h4]; group
      _ = l' * (u' * (u * l)) := by group
      _ = l' * (u' * (l * u)) := by rw [h1]
      _ = l' * ((u' * l) * u) := by group
      _ = l' * ((l * u') * u) := by rw [h3]
      _ = l' * l * (u' * u) := by group
      _ = l' * l * (u * u') := by rw [h5]
  rw [commutatorElement_def, commutatorElement_def,
    show u * l * (u' * l') * (u * l)⁻¹ * (u' * l')⁻¹ =
      (u * l * (u' * l')) * (u' * l' * (u * l))⁻¹ by group, e1, e2]
  group

open scoped commutatorElement in
theorem commutator_mul_central {Q : Type*} [Group Q] {a b z w : Q}
    (hz : ∀ g : Q, g * z = z * g) (hw : ∀ g : Q, g * w = w * g) : ⁅a * z, b * w⁆ = ⁅a, b⁆ := by
  have h1 : a * z * (b * w) = a * b * w * z := by
    rw [mul_assoc a z, ← hz (b * w)]
    group
  have h2 : w * a⁻¹ = a⁻¹ * w := (hw a⁻¹).symm
  simp only [commutatorElement_def]
  rw [h1]
  calc a * b * w * z * (a * z)⁻¹ * (b * w)⁻¹ = a * b * (w * a⁻¹) * w⁻¹ * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [h2]; group

open scoped Pointwise commutatorElement in
theorem commutator_mul_mul_of_comm {G : Type*} [Group G] {a b c d : G} (hca : c * a = a * c)
    (hcb : c * b = b * c) (hcd : c * d = d * c) (hda : d * a = a * d) (hdb : d * b = b * d) :
    ⁅c * a, d * b⁆ = ⁅a, b⁆ := by
  have hca' : Commute c a := hca
  have hcb' : Commute c b := hcb
  have hcd' : Commute c d := hcd
  have hda' : Commute d a := hda
  have hdb' : Commute d b := hdb
  have hC : Commute c (a * (d * b) * a⁻¹) :=
    (hca'.mul_right (hcd'.mul_right hcb')).mul_right hca'.inv_right
  have hD : Commute d (a * b * a⁻¹ * b⁻¹) :=
    ((hda'.mul_right hdb').mul_right hda'.inv_right).mul_right hdb'.inv_right
  calc ⁅c * a, d * b⁆ = c * (a * (d * b) * a⁻¹) * c⁻¹ * (d * b)⁻¹ := by
        rw [commutatorElement_def]; group
    _ = a * (d * b) * a⁻¹ * (d * b)⁻¹ := by rw [hC.eq]; group
    _ = (a * d) * b * a⁻¹ * b⁻¹ * d⁻¹ := by group
    _ = d * (a * b * a⁻¹ * b⁻¹) * d⁻¹ := by rw [← hda]; group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [hD.eq]; group
    _ = ⁅a, b⁆ := by rw [commutatorElement_def]

open scoped commutatorElement in
theorem commutator_mul_of_commute {G : Type*} [Group G] {a b z₁ z₂ : G} (h1 : Commute z₁ (b * z₂))
    (h2 : Commute a z₂) : ⁅a * z₁, b * z₂⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_commute.mpr h1,
    mul_one, mul_inv_cancel, one_mul, commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_eq_one_iff_commute.mpr h2, mul_one, mul_inv_cancel_right]

open scoped commutatorElement in
theorem commutator_mul_right_of_commute {Ω : Type*} [Group Ω] {x k' z' : Ω} (h : z' * x = x * z') :
    ⁅x, k' * z'⁆ = ⁅x, k'⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  have h' : z' * x⁻¹ = x⁻¹ * z' := (show Commute z' x from h).inv_right.eq
  have : x * (k' * z') * x⁻¹ * (k' * z')⁻¹ = x * k' * (z' * x⁻¹) * z'⁻¹ * k'⁻¹ := by group
  rw [this, h']
  group

open scoped commutatorElement in
theorem commutator_pow_of_commute {R : Type*} [Group R] {a w : R}
    (hc : Commute a ⁅a, w⁆) (n : ℕ) : ⁅a ^ n, w⁆ = ⁅a, w⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ⁅a ^ (n + 1), w⁆ = a * ⁅a ^ n, w⁆ * (a⁻¹ * ⁅a, w⁆) := by
      simp only [commutatorElement_def, pow_succ', mul_inv_rev]
      group
    rw [e, ih, pow_succ]
    have h2 : a * ⁅a, w⁆ ^ n = ⁅a, w⁆ ^ n * a := (hc.pow_right n).eq
    calc a * ⁅a, w⁆ ^ n * (a⁻¹ * ⁅a, w⁆) = (a * ⁅a, w⁆ ^ n) * a⁻¹ * ⁅a, w⁆ := by group
      _ = (⁅a, w⁆ ^ n * a) * a⁻¹ * ⁅a, w⁆ := by rw [h2]
      _ = ⁅a, w⁆ ^ n * ⁅a, w⁆ := by group

open scoped commutatorElement in
theorem ed_comm_left {Y : Type} [Group Y] (a b z : Y) (h : z * b = b * z) :
    ⁅a * z, b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  calc a * z * b * (a * z)⁻¹ * b⁻¹ = a * (z * b * z⁻¹) * a⁻¹ * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [h, mul_inv_cancel_right]

open scoped commutatorElement in
theorem ed_comm_right {Y : Type} [Group Y] (a b w : Y) (h : w * a = a * w) :
    ⁅a, b * w⁆ = ⁅a, b⁆ := by
  have h2 : w * a⁻¹ = a⁻¹ * w := by
    calc w * a⁻¹ = a⁻¹ * (a * w) * a⁻¹ := by group
      _ = a⁻¹ * (w * a) * a⁻¹ := by rw [h]
      _ = a⁻¹ * w := by group
  rw [commutatorElement_def, commutatorElement_def]
  calc a * (b * w) * a⁻¹ * (b * w)⁻¹ = a * b * (w * a⁻¹ * w⁻¹) * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [h2, mul_inv_cancel_right]

open scoped commutatorElement in
theorem excTL_comm_mul_commute {G : Type*} [Group G] {a c y : G} (h : Commute c y) :
    ⁅a * c, y⁆ = ⁅a, y⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  calc a * c * y * (c⁻¹ * a⁻¹) * y⁻¹ = a * (c * y * c⁻¹) * a⁻¹ * y⁻¹ := by group
    _ = a * y * a⁻¹ * y⁻¹ := by rw [h.eq, mul_inv_cancel_right]

open scoped commutatorElement in
theorem gmp_comm_mul_comm {G : Type*} [Group G] (x y z : G) :
    ⁅x * y, z⁆ = ⁅x, ⁅y, z⁆⁆ * ⁅y, z⁆ * ⁅x, z⁆ := by
  simp only [commutatorElement_def]
  group

open scoped commutatorElement in
theorem i183_commutatorElement_mul {G : Type*} [Group G] {a b c d : G} (hbc : Commute b c)
    (had : Commute a d) (hxa : Commute ⁅b, d⁆ a) (hxc : Commute ⁅b, d⁆ c) :
    ⁅a * b, c * d⁆ = ⁅a, c⁆ * ⁅b, d⁆ := by
  have h1 : d * a⁻¹ * d⁻¹ = a⁻¹ := by
    rw [← had.inv_left.eq]
    group
  have h2 : ⁅b, d⁆ * a⁻¹ * c⁻¹ = a⁻¹ * c⁻¹ * ⁅b, d⁆ := by
    rw [hxa.inv_right.eq, mul_assoc, hxc.inv_right.eq, ← mul_assoc]
  calc ⁅a * b, c * d⁆ = a * (b * c) * d * b⁻¹ * a⁻¹ * d⁻¹ * c⁻¹ := by group
    _ = a * c * ⁅b, d⁆ * (d * a⁻¹ * d⁻¹) * c⁻¹ := by rw [hbc.eq]; group
    _ = a * c * (⁅b, d⁆ * a⁻¹ * c⁻¹) := by rw [h1]; group
    _ = ⁅a, c⁆ * ⁅b, d⁆ := by rw [h2]; group

open scoped commutatorElement in
open scoped commutatorElement in
theorem lemma102_comm_mul_central_left {Y : Type} [Group Y] {a b z : Y} (hz : ∀ g : Y, g * z = z * g) :
    ⁅a * z, b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  calc a * z * b * (a * z)⁻¹ * b⁻¹ = a * (z * b) * (a * z)⁻¹ * b⁻¹ := by group
    _ = a * (b * z) * (a * z)⁻¹ * b⁻¹ := by rw [hz b]
    _ = a * b * (z * (a * z)⁻¹) * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by group

open scoped commutatorElement in
open scoped commutatorElement in
theorem lemma102_comm_mul_central_right {Y : Type} [Group Y] {a b z : Y} (hz : ∀ g : Y, g * z = z * g) :
    ⁅a, b * z⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  calc a * (b * z) * a⁻¹ * (b * z)⁻¹ = a * (b * z) * a⁻¹ * (z⁻¹ * b⁻¹) := by group
    _ = a * b * (z * a⁻¹) * (z⁻¹ * b⁻¹) := by group
    _ = a * b * (a⁻¹ * z) * (z⁻¹ * b⁻¹) := by rw [← hz a⁻¹]
    _ = a * b * a⁻¹ * b⁻¹ := by group

open scoped commutatorElement in
theorem m1f_comm_mul_left_central {G : Type*} [Group G] (a b k : G) (hk : ∀ g, g * k = k * g) :
    ⁅a * k, b⁆ = ⁅a, b⁆ := by
  have h : k * b * k⁻¹ = b := by
    rw [← hk b]
    group
  calc ⁅a * k, b⁆ = a * (k * b * k⁻¹) * a⁻¹ * b⁻¹ := by
        rw [commutatorElement_def]
        group
    _ = ⁅a, b⁆ := by rw [h, commutatorElement_def]

open scoped commutatorElement in
theorem mul_eq_of_comm' {G : Type*} [Group G] {g h k : G} (hk : ⁅g, h⁆ = k) :
    g * h = k * h * g := by
  rw [← hk, commutatorElement_def]
  group

open scoped commutatorElement in
theorem nb_comm_mul_mul {M : Type*} [Group M] {x x' y y' : M}
    (h1 : Commute x' y) (h2 : Commute x' y') (h3 : Commute y' x) :
    ⁅x * x', y * y'⁆ = ⁅x, y⁆ := by
  have h4 : x' * (y * y') * x'⁻¹ = y * y' := by
    rw [(h1.mul_right h2).eq, mul_inv_cancel_right]
  have h5 : y' * x⁻¹ * y'⁻¹ = x⁻¹ := by
    rw [h3.inv_right.eq, mul_inv_cancel_right]
  rw [commutatorElement_def, commutatorElement_def]
  calc x * x' * (y * y') * (x * x')⁻¹ * (y * y')⁻¹
      = x * (x' * (y * y') * x'⁻¹) * x⁻¹ * y'⁻¹ * y⁻¹ := by group
    _ = x * y * (y' * x⁻¹ * y'⁻¹) * y⁻¹ := by rw [h4]; group
    _ = x * y * x⁻¹ * y⁻¹ := by rw [h5]

open scoped commutatorElement in
theorem swap_of_comm {G : Type*} [Group G] (g h z : G) (hz : ⁅g, h⁆ = z) : g * h = z * (h * g) := by
  rw [← hz, commutatorElement_def]
  group

open scoped commutatorElement in
theorem uc22pwlie_comm_mul_central {X : Type} [Group X] (a b z w : X) (hz : ∀ g : X, g * z = z * g)
    (hw : ∀ g : X, g * w = w * g) : ⁅a * z, b * w⁆ = ⁅a, b⁆ := by
  have e1 : z * (b * w) * z⁻¹ = b * w := by rw [← hz (b * w)]; group
  have e2 : w * a⁻¹ * w⁻¹ = a⁻¹ := by rw [← hw a⁻¹]; group
  calc ⁅a * z, b * w⁆ = a * (z * (b * w) * z⁻¹) * a⁻¹ * (w⁻¹ * b⁻¹) := by
        simp only [commutatorElement_def, mul_inv_rev]; group
    _ = a * (b * w) * a⁻¹ * (w⁻¹ * b⁻¹) := by rw [e1]
    _ = a * b * (w * a⁻¹ * w⁻¹) * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [e2]
    _ = ⁅a, b⁆ := by simp [commutatorElement_def]

open scoped commutatorElement in
theorem y10xA_comm_central {Γ : Type} [Group Γ] {a b z w : Γ} (_hza : Commute z a)
    (hzb : Commute z b) (hwa : Commute w a) (_hwb : Commute w b) (hzw : Commute z w) :
    ⁅a * z, b * w⁆ = ⁅a, b⁆ := by
  have hzwz : z * w * z⁻¹ = w := by
    rw [hzw.eq]
    group
  have hwa' : w * a⁻¹ = a⁻¹ * w := (hwa.inv_right).eq
  rw [commutatorElement_def, commutatorElement_def]
  calc a * z * (b * w) * (a * z)⁻¹ * (b * w)⁻¹
      = a * (z * b) * w * z⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by group
    _ = a * (b * z) * w * z⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by rw [hzb.eq]
    _ = a * b * (z * w * z⁻¹) * a⁻¹ * w⁻¹ * b⁻¹ := by group
    _ = a * b * w * a⁻¹ * w⁻¹ * b⁻¹ := by rw [hzwz]
    _ = a * b * (w * a⁻¹) * w⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * w) * w⁻¹ * b⁻¹ := by rw [hwa']
    _ = a * b * a⁻¹ * b⁻¹ := by group

section

open scoped Pointwise commutatorElement
variable {X : Type*} [Group X] {a : X} {b : X} {b' : X}

theorem mul_right_eq (h : ⁅a, b'⁆ * b = b * ⁅a, b'⁆) :
    ⁅a, b * b'⁆ = ⁅a, b⁆ * ⁅a, b'⁆ := by
  calc ⁅a, b * b'⁆ = ⁅a, b⁆ * (b * ⁅a, b'⁆) * b⁻¹ := by
        simp only [commutatorElement_def]
        group
    _ = ⁅a, b⁆ * (⁅a, b'⁆ * b) * b⁻¹ := by rw [h]
    _ = ⁅a, b⁆ * ⁅a, b'⁆ := by group

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem comm_mul_of_commute {a b c : G} (h : a * c = c * a) :
    ⁅a, b * c⁆ = ⁅a, b⁆ := by
  have h' : c * a⁻¹ * c⁻¹ = a⁻¹ := by
    have hc : Commute a c := h
    rw [← (Commute.inv_left hc).eq, mul_inv_cancel_right]
  rw [commutatorElement_def, commutatorElement_def]
  calc a * (b * c) * a⁻¹ * (b * c)⁻¹ = a * b * (c * a⁻¹ * c⁻¹) * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [h']

theorem commutatorElement_mul_left_eq_mul_of_commute {a b x : G} (h1 : Commute a ⁅b, x⁆)
    (h2 : Commute ⁅a, x⁆ ⁅b, x⁆) : ⁅a * b, x⁆ = ⁅a, x⁆ * ⁅b, x⁆ := by
  calc ⁅a * b, x⁆ = a * ⁅b, x⁆ * x * a⁻¹ * x⁻¹ := by simp only [commutatorElement_def]; group
    _ = ⁅b, x⁆ * a * x * a⁻¹ * x⁻¹ := by rw [h1.eq]
    _ = ⁅b, x⁆ * ⁅a, x⁆ := by simp only [commutatorElement_def]; group
    _ = ⁅a, x⁆ * ⁅b, x⁆ := h2.eq.symm

theorem commutatorElement_mul_mul_eq_right_of_commute {a₁ a₂ d₁ d₂ : G} (h12 : Commute a₁ a₂)
    (h11 : Commute a₁ d₁) (h1₂ : Commute a₁ d₂) (h21 : Commute a₂ d₁) (h22 : Commute a₂ d₂) :
    ⁅a₁ * d₁, a₂ * d₂⁆ = ⁅d₁, d₂⁆ := by
  have hX : Commute a₁ (d₁ * a₂ * d₂ * d₁⁻¹) :=
    ((h11.mul_right h12).mul_right h1₂).mul_right h11.inv_right
  have hY : Commute a₂ (d₂ * d₁⁻¹ * d₂⁻¹) := (h22.mul_right h21.inv_right).mul_right h22.inv_right
  rw [commutatorElement_def, commutatorElement_def]
  calc a₁ * d₁ * (a₂ * d₂) * (a₁ * d₁)⁻¹ * (a₂ * d₂)⁻¹
      = (a₁ * (d₁ * a₂ * d₂ * d₁⁻¹) * a₁⁻¹) * d₂⁻¹ * a₂⁻¹ := by group
    _ = d₁ * (a₂ * (d₂ * d₁⁻¹ * d₂⁻¹) * a₂⁻¹) := by rw [hX.eq, mul_inv_cancel_right]; group
    _ = d₁ * d₂ * d₁⁻¹ * d₂⁻¹ := by rw [hY.eq, mul_inv_cancel_right]; group

theorem commutatorElement_mul_of_commute {a b e : G} (h : Commute a e) : ⁅a, b * e⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, h.commutator_eq]
  simp

theorem commutator_pow_left_of_commute {a b : G} (h : Commute ⁅a, b⁆ a) (n : ℕ) :
    ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n :=
  (h.symm.commutatorElement_pow_left n).symm

theorem mul_eq_commutatorElement_mul (s g : G) : s * g = ⁅s, g⁆ * g * s := by
  rw [commutatorElement_def]; group

theorem mul_left_eq {x x' y : G} (h₁ : ⁅x', y⁆ * x = x * ⁅x', y⁆)
    (h₂ : ⁅x', y⁆ * ⁅x, y⁆ = ⁅x, y⁆ * ⁅x', y⁆) : ⁅x * x', y⁆ = ⁅x, y⁆ * ⁅x', y⁆ := by
  have e : ⁅x * x', y⁆ = x * ⁅x', y⁆ * x⁻¹ * ⁅x, y⁆ := by
    rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
    group
  have h₁' : x * ⁅x', y⁆ * x⁻¹ = ⁅x', y⁆ := by rw [← h₁, mul_inv_cancel_right]
  rw [e, h₁', h₂]

theorem pow_mul_eq_of_commute {x y : G} (hy : Commute ⁅y, x⁆ y) (n : ℕ) :
    y ^ n * x = ⁅y, x⁆ ^ n * x * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hyx : y * x = ⁅y, x⁆ * x * y := by rw [commutatorElement_def]; group
    have hcy : ⁅y, x⁆ ^ n * y = y * ⁅y, x⁆ ^ n := (hy.pow_left n).eq
    calc y ^ (n + 1) * x = y * (y ^ n * x) := by rw [pow_succ', mul_assoc]
      _ = y * (⁅y, x⁆ ^ n * x * y ^ n) := by rw [ih]
      _ = (y * ⁅y, x⁆ ^ n) * x * y ^ n := by simp only [mul_assoc]
      _ = (⁅y, x⁆ ^ n * y) * x * y ^ n := by rw [hcy]
      _ = ⁅y, x⁆ ^ n * (y * x) * y ^ n := by simp only [mul_assoc]
      _ = ⁅y, x⁆ ^ n * (⁅y, x⁆ * x * y) * y ^ n := by rw [hyx]
      _ = ⁅y, x⁆ ^ (n + 1) * x * y ^ (n + 1) := by
        rw [pow_succ ⁅y, x⁆ n, pow_succ' y n]; simp only [mul_assoc]

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem comm_aux_right {a b x : G} (ha : a * x = x * a) (hac : a * ⁅b, x⁆ = ⁅b, x⁆ * a) :
    ⁅a * b, x⁆ = ⁅b, x⁆ := by
  have e : ⁅a * b, x⁆ = a * ⁅b, x⁆ * a⁻¹ * ⁅a, x⁆ := by
    simp only [commutatorElement_def]
    group
  have h1 : ⁅a, x⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2 ha
  rw [e, h1, mul_one, hac]
  group

set_option linter.unusedSectionVars false in
theorem s151t_comm_mul_of_central {a b w : G} (h : w * a = a * w) :
    ⁅a, b * w⁆ = ⁅a, b⁆ := by
  have h' : w * a⁻¹ * w⁻¹ = a⁻¹ := by
    have : w * a⁻¹ = a⁻¹ * w := (Commute.inv_right (show Commute w a from h)).eq
    rw [this, mul_inv_cancel_right]
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  calc a * (b * w) * a⁻¹ * (w⁻¹ * b⁻¹) = a * b * (w * a⁻¹ * w⁻¹) * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [h']

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem comm_mul_right {c a x : G} (hca : Commute c a) (hcx : Commute c x) :
    ⁅x, c * a⁆ = ⁅x, a⁆ := by
  have hW : Commute c (x * a * x⁻¹ * a⁻¹) :=
    (((hcx.mul_right hca).mul_right hcx.inv_right).mul_right hca.inv_right)
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  calc x * (c * a) * x⁻¹ * (a⁻¹ * c⁻¹) = c * (x * a * x⁻¹ * a⁻¹) * c⁻¹ := by
        rw [← mul_assoc x c a, ← hcx.eq]; simp only [mul_assoc]
    _ = x * a * x⁻¹ * a⁻¹ := by rw [hW.eq]; simp only [mul_assoc, mul_inv_cancel, mul_one]

omit [Finite G] in
theorem commutator_mul_of_comm {a b c d : G} (hca : Commute c a) (hcb : Commute c b)
    (hda : Commute d a) (hdb : Commute d b) : ⁅a * c, b * d⁆ = ⁅a, b⁆ * ⁅c, d⁆ := by
  simp only [commutatorElement_def]
  calc a * c * (b * d) * (a * c)⁻¹ * (b * d)⁻¹
      = a * (c * b) * d * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by group
    _ = a * (b * c) * d * c⁻¹ * a⁻¹ * d⁻¹ * b⁻¹ := by rw [hcb.eq]
    _ = a * b * (c * d * c⁻¹) * a⁻¹ * d⁻¹ * b⁻¹ := by group
    _ = a * b * a⁻¹ * (c * d * c⁻¹) * d⁻¹ * b⁻¹ := by
        rw [mul_assoc (a * b) (c * d * c⁻¹) a⁻¹,
          (((hca.mul_left hda).mul_left hca.inv_left).inv_right).eq]
        group
    _ = a * b * a⁻¹ * (c * d * c⁻¹ * d⁻¹) * b⁻¹ := by group
    _ = a * b * a⁻¹ * b⁻¹ * (c * d * c⁻¹ * d⁻¹) := by
        rw [mul_assoc (a * b * a⁻¹) (c * d * c⁻¹ * d⁻¹) b⁻¹,
          ((((hcb.mul_left hdb).mul_left hcb.inv_left).mul_left hdb.inv_left).inv_right).eq]
        group

end

section

open scoped commutatorElement
variable {H : Type*} [Group H]

theorem commutator_mul_left_of_commute {a b k : H} (h : k * b = b * k) : ⁅a * k, b⁆ = ⁅a, b⁆ := by
  simp only [commutatorElement_def, mul_inv_rev]
  rw [show a * k * b * (k⁻¹ * a⁻¹) * b⁻¹ = a * (k * b) * k⁻¹ * a⁻¹ * b⁻¹ by group, h]
  group

end

section

open scoped commutatorElement
variable {H : Type} [Group H]

theorem comm_mul_left {ζ x y : H} (hx : Commute ζ x) (hy : Commute ζ y) :
    ⁅ζ * x, y⁆ = ⁅x, y⁆ := by
  have hw : Commute ζ (x * y * x⁻¹) := (hx.mul_right hy).mul_right hx.inv_right
  calc ⁅ζ * x, y⁆ = ζ * (x * y * x⁻¹) * ζ⁻¹ * y⁻¹ := by simp only [commutatorElement_def]; group
    _ = ⁅x, y⁆ := by rw [hw.eq, mul_inv_cancel_right]; simp only [commutatorElement_def]

theorem commutator_mul_mul_of_commute' {a b c d : H} (hbc : Commute b c)
    (hbd : Commute b d) (hda : Commute d a) : ⁅a * b, c * d⁆ = ⁅a, c⁆ := by
  have e1 : b * c * d * b⁻¹ = c * d := by
    rw [hbc.eq, mul_assoc c b d, hbd.eq]
    group
  rw [commutatorElement_def, commutatorElement_def]
  calc a * b * (c * d) * (a * b)⁻¹ * (c * d)⁻¹ = a * (b * c * d * b⁻¹) * a⁻¹ * d⁻¹ * c⁻¹ := by
        group
    _ = a * c * (d * a⁻¹) * d⁻¹ * c⁻¹ := by rw [e1]; group
    _ = a * c * (a⁻¹ * d) * d⁻¹ * c⁻¹ := by rw [hda.inv_right.eq]
    _ = a * c * a⁻¹ * c⁻¹ := by group

end

section

open scoped commutatorElement
variable {J : Type*} [Group J]

theorem comm_mul_right_of_central {x y y' : J}
    (hy' : ∀ g, g * ⁅x, y'⁆ = ⁅x, y'⁆ * g) :
    ⁅x, y * y'⁆ = ⁅x, y⁆ * ⁅x, y'⁆ := by
  have h1 : x * y * x⁻¹ = ⁅x, y⁆ * y := by rw [commutatorElement_def]; group
  have h2 : x * y' * x⁻¹ = ⁅x, y'⁆ * y' := by rw [commutatorElement_def]; group
  calc ⁅x, y * y'⁆ = (x * y * x⁻¹) * (x * y' * x⁻¹) * y'⁻¹ * y⁻¹ := by
        rw [commutatorElement_def]; group
    _ = ⁅x, y⁆ * (y * ⁅x, y'⁆) * y⁻¹ := by rw [h1, h2]; group
    _ = ⁅x, y⁆ * ⁅x, y'⁆ := by rw [hy' y]; group

end

section

open scoped commutatorElement
variable {K : Type*} [Group K]

end

section

open scoped commutatorElement
variable {K : Type} [Group K]

theorem comm_mul_left_central {t a b : K} (hta : t * a = a * t) (htb : t * b = b * t) :
    ⁅t * a, b⁆ = ⁅a, b⁆ := by
  have hc : t * (a * b * a⁻¹) = (a * b * a⁻¹) * t :=
    (((show Commute t a from hta).mul_right (show Commute t b from htb)).mul_right
      (show Commute t a from hta).inv_right).eq
  simp only [commutatorElement_def]
  calc t * a * b * (t * a)⁻¹ * b⁻¹ = (t * (a * b * a⁻¹) * t⁻¹) * b⁻¹ := by group
    _ = ((a * b * a⁻¹) * t * t⁻¹) * b⁻¹ := by rw [hc]
    _ = a * b * a⁻¹ * b⁻¹ := by group

end

section

open scoped commutatorElement
variable {Y : Type*} [Group Y]

theorem commutatorElement_mul_eq {a b z w : Y} (hzb : Commute z b) (hwa : Commute w a)
    (hzw : Commute z w) : ⁅a * z, b * w⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  calc a * z * (b * w) * (a * z)⁻¹ * (b * w)⁻¹
      = a * (z * b) * w * z⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by group
    _ = a * (b * z) * w * z⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by rw [hzb.eq]
    _ = a * b * (z * w * z⁻¹) * a⁻¹ * w⁻¹ * b⁻¹ := by group
    _ = a * b * w * a⁻¹ * w⁻¹ * b⁻¹ := by rw [hzw.eq, mul_inv_cancel_right]
    _ = a * b * (w * a⁻¹) * w⁻¹ * b⁻¹ := by group
    _ = a * b * (a⁻¹ * w) * w⁻¹ * b⁻¹ := by rw [hwa.inv_right.eq]
    _ = a * b * a⁻¹ * b⁻¹ := by group

end

section

open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

theorem commutatorElement_mul_right_of_comm {x y z : Γ} (h : y * ⁅x, z⁆ = ⁅x, z⁆ * y) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * ⁅x, z⁆ := by
  have e : ⁅x, y * z⁆ = ⁅x, y⁆ * (y * ⁅x, z⁆ * y⁻¹) := by
    simp only [commutatorElement_def]
    group
  rw [e, h, mul_inv_cancel_right]

end

section

universe u

open scoped Pointwise commutatorElement BigOperators in
/-- `[a, b·c] = [a,b]·[a,c]` when `b` commutes with `[a,c]`. -/
theorem bh_commutatorElement_mul_of_comm {A : Type u} [Group A] (a b c : A)
    (h : b * ⁅a, c⁆ = ⁅a, c⁆ * b) : ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  calc
    ⁅a, b⁆ * b * ⁅a, c⁆ * b⁻¹ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := by group
    _ = ⁅a, b⁆ * ⁅a, c⁆ := by
      rw [h]
      group

open scoped commutatorElement in
/-- Commutators of central-decomposed elements reduce to the `E`-part. -/
lemma commutator_eq_of_central_decomposition
    {G : Type u} [Group G]
    {z₁ z₂ e₁ e₂ x y : G}
    (hx : x = z₁ * e₁) (hy : y = z₂ * e₂)
    (hz₁e₁ : z₁ * e₁ = e₁ * z₁) (hz₁e₂ : z₁ * e₂ = e₂ * z₁)
    (hz₂e₁ : z₂ * e₁ = e₁ * z₂) (hz₂e₂ : z₂ * e₂ = e₂ * z₂)
    (hz₁y : z₁ * y = y * z₁) (hz₂x : z₂ * x = x * z₂) :
    ⁅x, y⁆ = ⁅e₁, e₂⁆ := by
  have hz₁z₂ : z₁ * z₂ = z₂ * z₁ := by
    have h1 : z₁ * z₂ * e₂ = z₂ * z₁ * e₂ := by
      calc
        z₁ * z₂ * e₂ = z₁ * (z₂ * e₂) := by rw [mul_assoc]
        _ = (z₂ * e₂) * z₁ := by
          rw [hy] at hz₁y
          exact hz₁y
        _ = z₂ * (e₂ * z₁) := by rw [mul_assoc]
        _ = z₂ * (z₁ * e₂) := by rw [hz₁e₂]
        _ = z₂ * z₁ * e₂ := by rw [mul_assoc]
    exact mul_right_cancel h1
  have hz₂z₁ : z₂ * z₁ = z₁ * z₂ := by
    have h2 : z₂ * z₁ * e₁ = z₁ * z₂ * e₁ := by
      calc
        z₂ * z₁ * e₁ = z₂ * (z₁ * e₁) := by rw [mul_assoc]
        _ = (z₁ * e₁) * z₂ := by
          rw [hx] at hz₂x
          exact hz₂x
        _ = z₁ * (e₁ * z₂) := by rw [mul_assoc]
        _ = z₁ * (z₂ * e₁) := by rw [hz₂e₁]
        _ = z₁ * z₂ * e₁ := by rw [mul_assoc]
    exact mul_right_cancel h2
  have hz1_y : ⁅z₁, z₂ * e₂⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    calc
      z₁ * (z₂ * e₂) = (z₁ * z₂) * e₂ := by rw [mul_assoc]
      _ = (z₂ * z₁) * e₂ := by rw [hz₁z₂]
      _ = z₂ * (z₁ * e₂) := by rw [mul_assoc]
      _ = z₂ * (e₂ * z₁) := by rw [hz₁e₂]
      _ = (z₂ * e₂) * z₁ := by rw [mul_assoc]
  have hz2_e1 : ⁅e₁, z₂⁆ = 1 := by
    rw [commutatorElement_eq_one_iff_mul_comm]
    exact hz₂e₁.symm
  have hc₂e₁ : Commute z₂ e₁ := hz₂e₁
  have hc₂e₂ : Commute z₂ e₂ := hz₂e₂
  have hc₂c : Commute z₂ (e₁ * e₂ * e₁⁻¹ * e₂⁻¹) :=
    (((hc₂e₁.mul_right hc₂e₂).mul_right hc₂e₁.inv_right).mul_right hc₂e₂.inv_right)
  have hcomm1 : ⁅e₁, z₂ * e₂⁆ = ⁅e₁, e₂⁆ := by
    rw [commutatorElement_mul_right_eq_mul_conj]
    rw [hz2_e1, one_mul]
    rw [commutatorElement_def]
    rw [hc₂c.eq, mul_assoc, mul_inv_cancel, mul_one]
  have hc₁e₁ : Commute z₁ e₁ := hz₁e₁
  have hc₁e₂ : Commute z₁ e₂ := hz₁e₂
  have hc₁c : Commute z₁ (e₁ * e₂ * e₁⁻¹ * e₂⁻¹) :=
    (((hc₁e₁.mul_right hc₁e₂).mul_right hc₁e₁.inv_right).mul_right hc₁e₂.inv_right)
  calc
    ⁅x, y⁆ = ⁅z₁ * e₁, z₂ * e₂⁆ := by rw [hx, hy]
    _ = z₁ * ⁅e₁, z₂ * e₂⁆ * z₁⁻¹ * ⁅z₁, z₂ * e₂⁆ :=
      commutatorElement_mul_left_eq_conj_mul z₁ e₁ (z₂ * e₂)
    _ = z₁ * ⁅e₁, e₂⁆ * z₁⁻¹ * 1 := by rw [hcomm1, hz1_y]
    _ = ⁅e₁, e₂⁆ := by
      rw [mul_one]
      rw [commutatorElement_def]
      rw [hc₁c.eq, mul_assoc, mul_inv_cancel, mul_one]

open scoped commutatorElement in
lemma commutator_mul_right_of_central {G : Type*} [Group G] {t z s : G}
    (hz : ∀ x : G, z * x = x * z) : ⁅t, z * s⁆ = ⁅t, s⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj,
    commutatorElement_eq_one_iff_mul_comm.mpr (hz t).symm, one_mul]
  rw [hz ⁅t, s⁆, mul_assoc, mul_inv_cancel, mul_one]

open scoped commutatorElement in
theorem fg_comm_central_left {G : Type*} [Group G] {z : G}
    (hz : ∀ g : G, z * g = g * z) (x y : G) : ⁅z * x, y⁆ = ⁅x, y⁆ := by
  have h := hz (x * y * x⁻¹)
  calc ⁅z * x, y⁆ = (z * (x * y * x⁻¹)) * z⁻¹ * y⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = ((x * y * x⁻¹) * z) * z⁻¹ * y⁻¹ := by rw [h]
    _ = ⁅x, y⁆ := by simp only [commutatorElement_def]; group

open scoped commutatorElement in
theorem fg_comm_central_right {G : Type*} [Group G] {z : G}
    (hz : ∀ g : G, z * g = g * z) (x y : G) : ⁅x, z * y⁆ = ⁅x, y⁆ := by
  have h := hz (x * y * x⁻¹ * y⁻¹)
  calc ⁅x, z * y⁆ = (x * z) * y * x⁻¹ * y⁻¹ * z⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = (z * x) * y * x⁻¹ * y⁻¹ * z⁻¹ := by rw [hz x]
    _ = (z * (x * y * x⁻¹ * y⁻¹)) * z⁻¹ := by group
    _ = ((x * y * x⁻¹ * y⁻¹) * z) * z⁻¹ := by rw [h]
    _ = ⁅x, y⁆ := by simp only [commutatorElement_def]; group

open scoped commutatorElement Pointwise in
lemma invCoreAux_commutator_mul_right {G : Type*} [Group G] {x w y : G}
    (hwx : Commute w x) (hwy : Commute w y) : ⁅x, w * y⁆ = ⁅x, y⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, hwx.symm.commutator_eq, one_mul]
  calc w * ⁅x, y⁆ * w⁻¹ = ⁅w * x * w⁻¹, w * y * w⁻¹⁆ := conjugate_commutatorElement x y w
    _ = ⁅x, y⁆ := by rw [hwx.eq, hwy.eq]; simp [mul_assoc]

open scoped commutatorElement in
theorem y10x_comm_central {H : Type} [Group H] {A B u v : H}
    (hu_A : Commute u A) (hu_B : Commute u B) (hv_A : Commute v A) (hv_B : Commute v B) (huv : Commute u v) :
    ⁅u * A, v * B⁆ = ⁅A, B⁆ := by
  have hCu : Commute u ⁅A, B⁆ := by
    rw [commutatorElement_def]
    exact ((hu_A.mul_right hu_B).mul_right hu_A.inv_right).mul_right hu_B.inv_right
  have hCv : Commute v ⁅A, B⁆ := by
    rw [commutatorElement_def]
    exact ((hv_A.mul_right hv_B).mul_right hv_A.inv_right).mul_right hv_B.inv_right
  have h1 : ⁅u * A, v⁆ = 1 := commutatorElement_eq_one_iff_commute.2 (huv.mul_left hv_A.symm)
  have h2 : ⁅u * A, B⁆ = u * ⁅A, B⁆ * u⁻¹ := by
    rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_eq_one_iff_commute.2 hu_B, mul_one]
  rw [commutatorElement_mul_right_eq_mul_conj, h1, h2, one_mul, hCu.eq, mul_inv_cancel_right,
    hCv.eq, mul_inv_cancel_right]

section

open scoped Pointwise
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
lemma commutator_mul_left_eq {a b x : G} (h : Commute b x) :
    ⁅a * b, x⁆ = ⁅a, x⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, h.commutator_eq]
  group

end

section

open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem b15_S4C_commutator_mul_right {z x y : G} (hzx : z * x = x * z)
    (hzy : z * y = y * z) : ⁅x, z * y⁆ = ⁅x, y⁆ := by
  have h1 : Commute z (x * y * x⁻¹ * y⁻¹) :=
    ((((show Commute z x from hzx).mul_right (show Commute z y from hzy)).mul_right
      (show Commute z x from hzx).inv_right).mul_right (show Commute z y from hzy).inv_right)
  have h2 : z * (x * y * x⁻¹ * y⁻¹) * z⁻¹ = x * y * x⁻¹ * y⁻¹ := by
    rw [h1.eq]; group
  rw [commutatorElement_def, commutatorElement_def]
  calc x * (z * y) * x⁻¹ * (z * y)⁻¹ = z * (x * y * x⁻¹ * y⁻¹) * z⁻¹ := by
        have hxz : x * z = z * x := hzx.symm
        calc x * (z * y) * x⁻¹ * (z * y)⁻¹ = (x * z) * y * x⁻¹ * y⁻¹ * z⁻¹ := by group
          _ = (z * x) * y * x⁻¹ * y⁻¹ * z⁻¹ := by rw [hxz]
          _ = z * (x * y * x⁻¹ * y⁻¹) * z⁻¹ := by group
    _ = x * y * x⁻¹ * y⁻¹ := h2

end

section

open scoped commutatorElement
variable {G : Type*} [Group G]

theorem commElt_mul_central_left {z : G} (hz : ∀ g, g * z = z * g) (s g : G) :
    ⁅s * z, g⁆ = ⁅s, g⁆ := by
  have hzg : z * g * z⁻¹ = g := by rw [← hz g, mul_inv_cancel_right]
  calc ⁅s * z, g⁆ = s * (z * g * z⁻¹) * s⁻¹ * g⁻¹ := by simp only [commutatorElement_def]; group
    _ = ⁅s, g⁆ := by rw [hzg, commutatorElement_def]

end

section

open scoped commutatorElement
variable {G : Type} [Group G]

theorem comm_mul_mul_eq_ch619 {a b z z' : G}
    (hzb : z * b = b * z) (hz'a : z' * a = a * z') (hzz' : z * z' = z' * z) :
    ⁅a * z, b * z'⁆ = ⁅a, b⁆ := by
  have e1 : z * (b * z') * z⁻¹ = b * z' := by
    have : z * (b * z') = (b * z') * z := by
      rw [← mul_assoc, hzb, mul_assoc, hzz', ← mul_assoc]
    rw [this]
    group
  have e2 : z' * a⁻¹ * z'⁻¹ = a⁻¹ := by
    have : z' * a⁻¹ = a⁻¹ * z' := by
      have h1 : a * z' = z' * a := hz'a.symm
      calc z' * a⁻¹ = a⁻¹ * (a * z') * a⁻¹ := by group
        _ = a⁻¹ * (z' * a) * a⁻¹ := by rw [h1]
        _ = a⁻¹ * z' := by group
    rw [this]
    group
  calc ⁅a * z, b * z'⁆ = a * (z * (b * z') * z⁻¹) * a⁻¹ * z'⁻¹ * b⁻¹ := by
        simp only [commutatorElement_def]
        group
    _ = a * (b * z') * a⁻¹ * z'⁻¹ * b⁻¹ := by rw [e1]
    _ = a * b * (z' * a⁻¹ * z'⁻¹) * b⁻¹ := by group
    _ = ⁅a, b⁆ := by
        rw [e2]
        simp only [commutatorElement_def]

lemma commutatorElement_mul_right_expand (w a b : G) :
    ⁅w, a * b⁆ = ⁅w, a⁆ * ⁅a, ⁅w, b⁆⁆ * ⁅w, b⁆ := by
  simp only [commutatorElement_def]
  group

theorem fiveInv_comm_swap (x y : G) : x * y = ⁅x, y⁆ * (y * x) := by
  rw [commutatorElement_def]; group

theorem fz_commutator_mul_mul {y₁ r₁ y₂ r₂ : G}
    (h₁₁ : Commute y₁ r₁) (h₁₂ : Commute y₁ r₂)
    (h₂₁ : Commute y₂ r₁) (h₂₂ : Commute y₂ r₂) :
    ⁅y₁ * r₁, y₂ * r₂⁆ = ⁅y₁, y₂⁆ * ⁅r₁, r₂⁆ := by
  set d := ⁅r₁, r₂⁆ with hd
  have h3 : Commute y₁ d := by
    rw [hd, commutatorElement_def]
    exact ((h₁₁.mul_right h₁₂).mul_right h₁₁.inv_right).mul_right h₁₂.inv_right
  have h4 : Commute y₂ d := by
    rw [hd, commutatorElement_def]
    exact ((h₂₁.mul_right h₂₂).mul_right h₂₁.inv_right).mul_right h₂₂.inv_right
  have k1 : r₁ * y₂ * r₁⁻¹ = y₂ := by rw [h₂₁.eq.symm]; group
  have k2 : r₁ * r₂ * r₁⁻¹ = d * r₂ := by rw [hd, commutatorElement_def]; group
  have k3 : y₁ * d * y₁⁻¹ = d := by rw [h3.eq]; group
  have k4 : y₁ * r₂ * y₁⁻¹ = r₂ := by rw [h₁₂.eq]; group
  have k5 : d * y₂⁻¹ = y₂⁻¹ * d := (h4.symm.inv_right).eq
  calc ⁅y₁ * r₁, y₂ * r₂⁆
      = y₁ * ((r₁ * y₂ * r₁⁻¹) * (r₁ * r₂ * r₁⁻¹)) * y₁⁻¹ * r₂⁻¹ * y₂⁻¹ := by
        rw [commutatorElement_def]; group
    _ = (y₁ * y₂ * y₁⁻¹) * (y₁ * d * y₁⁻¹) * (y₁ * r₂ * y₁⁻¹)
          * r₂⁻¹ * y₂⁻¹ := by rw [k1, k2]; group
    _ = (y₁ * y₂ * y₁⁻¹) * (d * y₂⁻¹) := by rw [k3, k4]; group
    _ = ⁅y₁, y₂⁆ * d := by rw [k5, commutatorElement_def]; group

theorem q8d8_comm_of_swap {g₁ g₂ c : G} (h : g₁ * g₂ = c * (g₂ * g₁)) : ⁅g₁, g₂⁆ = c := by
  rw [commutatorElement_def, h]
  group

theorem y10xF_comm_central {g h z z' : G} (_hzg : z * g = g * z)
    (hzh : z * h = h * z) (hz'g : z' * g = g * z') (_hz'h : z' * h = h * z')
    (hzz' : z * z' = z' * z) :
    ⁅g * z, h * z'⁆ = ⁅g, h⁆ := by
  have hz'g' : z' * g⁻¹ = g⁻¹ * z' := by
    calc z' * g⁻¹ = g⁻¹ * (g * z') * g⁻¹ := by group
      _ = g⁻¹ * (z' * g) * g⁻¹ := by rw [← hz'g]
      _ = g⁻¹ * z' := by group
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
  calc g * z * (h * z') * (z⁻¹ * g⁻¹) * (z'⁻¹ * h⁻¹)
      = g * (z * h) * z' * z⁻¹ * g⁻¹ * z'⁻¹ * h⁻¹ := by group
    _ = g * (h * z) * z' * z⁻¹ * g⁻¹ * z'⁻¹ * h⁻¹ := by rw [hzh]
    _ = g * h * (z * z') * z⁻¹ * g⁻¹ * z'⁻¹ * h⁻¹ := by group
    _ = g * h * (z' * z) * z⁻¹ * g⁻¹ * z'⁻¹ * h⁻¹ := by rw [hzz']
    _ = g * h * z' * g⁻¹ * z'⁻¹ * h⁻¹ := by group
    _ = g * h * (z' * g⁻¹) * z'⁻¹ * h⁻¹ := by group
    _ = g * h * (g⁻¹ * z') * z'⁻¹ * h⁻¹ := by rw [hz'g']
    _ = g * h * g⁻¹ * h⁻¹ := by group

end

section

open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem commutator_mul_left_of_comm {p p' x : G} (h1 : p * ⁅p', x⁆ = ⁅p', x⁆ * p)
    (h2 : ⁅p, x⁆ * ⁅p', x⁆ = ⁅p', x⁆ * ⁅p, x⁆) : ⁅p * p', x⁆ = ⁅p, x⁆ * ⁅p', x⁆ := by
  have e : ⁅p * p', x⁆ = (p * ⁅p', x⁆ * p⁻¹) * ⁅p, x⁆ := by
    simp only [commutatorElement_def]; group
  have h3 : p * ⁅p', x⁆ * p⁻¹ = ⁅p', x⁆ := by rw [h1]; group
  rw [e, h3]
  exact h2.symm

omit [Finite G] in
lemma q8d8_swap {x y z : G} (h : ⁅x, y⁆ = z) : x * y = z * (y * x) := by
  rw [commutatorElement_def] at h
  calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
    _ = z * (y * x) := by rw [h]

end

end

end CFSG

end

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.FFSporadic
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.HardMathSupport.Dickson.BMRows.M13Normal.commutator_mul_central_left {a b k : G} (hk : ∀ g, k * g = g * k) : ⁅a * k, b⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul,
    (commutatorElement_eq_one_iff_mul_comm (g₁ := k) (g₂ := b)).2 (hk b)]
  simp

end CFSG.HardMathSupport.Cooperstein.Coordinator.FFSporadic
