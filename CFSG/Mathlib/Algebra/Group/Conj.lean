module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Tactic.Group
public import Init.Core
public import Init.Data.Zero
public import Init.Ext
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Conj`

Lemmas about notions from `Mathlib.Algebra.Group.Conj` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem isConj_conj_iff {G : Type} [Group G] (a x y : G) :
    IsConj a (y * x * y⁻¹) ↔ IsConj a x := by
  have hx : IsConj x (y * x * y⁻¹) := isConj_iff.2 ⟨y, rfl⟩
  exact ⟨fun h' => h'.trans hx.symm, fun h' => h'.trans hx⟩

theorem isConj_conj_inv {G : Type} [Group G] (g x : G) : IsConj x (g⁻¹ * x * g) :=
  isConj_iff.2 ⟨g⁻¹, by rw [inv_inv]⟩

theorem isConj_equiv_iff {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (a b : G) :
    IsConj (e a) (e b) ↔ IsConj a b :=
  ⟨fun h => by simpa using e.symm.toMonoidHom.map_isConj h, fun h => e.toMonoidHom.map_isConj h⟩

theorem isConj_hom {G H : Type*} [Group G] [Group H] (f : G →* H) {x z : G} (h : IsConj x z) :
    IsConj (f x) (f z) := by
  rw [isConj_iff] at h ⊢
  obtain ⟨c, rfl⟩ := h
  exact ⟨f c, by simp only [map_mul, map_inv]⟩

theorem isConj_map_iff {G H : Type*} [Group G] [Group H] (e : G ≃* H) {a b : G} :
    IsConj (e a) (e b) ↔ IsConj a b := by
  refine ⟨fun h => ?_, fun h => e.toMonoidHom.map_isConj h⟩
  simpa using e.symm.toMonoidHom.map_isConj h

theorem isConj_of_conj {G : Type*} [Group G] (a g : G) : IsConj a (g⁻¹ * a * g) :=
  isConj_iff.2 ⟨g⁻¹, by rw [inv_inv]⟩

theorem isConj_of_conj_eq {G : Type*} [Group G] {s t p g h : G} (hg : g * s * g⁻¹ = p)
    (hh : h * t * h⁻¹ = p) : IsConj s t := by
  refine isConj_iff.2 ⟨h⁻¹ * g, ?_⟩
  calc h⁻¹ * g * s * (h⁻¹ * g)⁻¹ = h⁻¹ * (g * s * g⁻¹) * h := by group
    _ = h⁻¹ * (h * t * h⁻¹) * h := by rw [hg, hh]
    _ = t := by group

theorem isConj_of_eq {G : Type*} [Group G] {T A c : G} (h : c * T = A * c) : IsConj T A := by
  refine isConj_iff.2 ⟨c, ?_⟩
  rw [h]; group

theorem isConj_of_pow_odd {G : Type*} [Group G] {s r : G} (hs : s ^ 2 = 1) (hr : r ^ 2 = 1)
    {m : ℕ} (hm : m % 2 = 1) (h : (s * r) ^ m = 1) : IsConj r s := by
  have hr2 : r * r = 1 := by rw [← pow_two, hr]
  have hri : r⁻¹ = r := inv_eq_of_mul_eq_one_right hr2
  have hsi : s⁻¹ = s := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hs])
  have h1 : r * (s * r)⁻¹ = s * r * r := by
    rw [mul_inv_rev, hri, hsi, ← mul_assoc, hr2, one_mul, mul_assoc, hr2, mul_one]
  have h2 : ∀ j : ℕ, r * ((s * r)⁻¹) ^ j = (s * r) ^ j * r := by
    intro j
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, one_mul]
    | succ j ih =>
      calc r * ((s * r)⁻¹) ^ (j + 1) = r * (s * r)⁻¹ * ((s * r)⁻¹) ^ j := by
            rw [pow_succ', mul_assoc]
        _ = s * r * (r * ((s * r)⁻¹) ^ j) := by rw [h1, mul_assoc]
        _ = (s * r) ^ (j + 1) * r := by rw [ih, ← mul_assoc, ← pow_succ']
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  refine isConj_iff.2 ⟨(s * r) ^ (k + 1), ?_⟩
  rw [mul_assoc, ← inv_pow, h2, ← mul_assoc, ← pow_add,
    show k + 1 + (k + 1) = 2 * k + 1 + 1 by ring, pow_succ, h, one_mul, mul_assoc, hr2, mul_one]

theorem nk_isConj_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {x y : X}
    (h : IsConj (e x) (e y)) : IsConj x y := by
  simpa using MonoidHom.map_isConj e.symm.toMonoidHom h

section

open Equiv Equiv.Perm
variable {G : Type} [Group G]

end

section

variable {E : Type} [Group E]

theorem burnsideF4gD4Inv_eq_one_of_isConj {x y : E} (h : IsConj x y) (hy : y = 1) : x = 1 :=
  isConj_one_left.1 (hy ▸ h)

theorem burnsideF4gU4Inv_conj_sq {x y : E} (hxy : IsConj x y) (hx : x * x = 1) : y * y = 1 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hxy
  rw [← hc]
  have : c * x * c⁻¹ * (c * x * c⁻¹) = c * (x * x) * c⁻¹ := by group
  rw [this, hx]
  group

end

section

variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem isConj_inv {a b : G} (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, by group⟩

end

section

variable {G : Type} [Group G]

theorem isConj_conj_conj {u v : G} (g : G) (h : IsConj u v) : IsConj u (g * v * g⁻¹) :=
  h.trans (isConj_iff.2 ⟨g, rfl⟩)

theorem isConj_mul_comm (x y : G) : IsConj (x * y) (y * x) :=
  isConj_iff.2 ⟨x⁻¹, by group⟩

end

section

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem mul_self_eq_one_of_isConj {z x : G} (hz : z * z = 1) (hx : IsConj z x) : x * x = 1 := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 hx
  calc c * z * c⁻¹ * (c * z * c⁻¹) = c * (z * z) * c⁻¹ := by group
    _ = 1 := by rw [hz]; group

end

section

variable {G : Type} [Group G] [Finite G] {z : G}

omit [Finite G] in
theorem exists_inv_conj {v : G} (h : IsConj z v) : ∃ g : G, v = g⁻¹ * z * g := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  exact ⟨c⁻¹, by rw [← hc]; simp⟩

end

section

universe u

theorem conj_ne_one {G : Type} [Group G] {p x : G} (hp : p ≠ 1) (h : IsConj p x) :
    x ≠ 1 := by
  intro hx
  rw [hx] at h
  exact hp (isConj_one_left.mp h)

/-- Two pairs are conjugate exactly when their respective components are
conjugate. -/
theorem isConj_prod_iff
    {G H : Type*} [Group G] [Group H] (x y : G × H) :
    IsConj x y ↔ IsConj x.1 y.1 ∧ IsConj x.2 y.2 := by
  constructor
  · intro hxy
    rcases (isConj_iff.mp hxy) with ⟨z, hz⟩
    constructor
    · exact isConj_iff.mpr ⟨z.1, congrArg Prod.fst hz⟩
    · exact isConj_iff.mpr ⟨z.2, congrArg Prod.snd hz⟩
  · rintro ⟨hx, hy⟩
    rcases (isConj_iff.mp hx) with ⟨z, hz⟩
    rcases (isConj_iff.mp hy) with ⟨w, hw⟩
    exact isConj_iff.mpr ⟨(z, w), Prod.ext hz hw⟩

open scoped IsMulCommutative in
theorem step7_conjClass_one_eq_one
    {G : Type u} [Group G] {x : (ConjClasses.mk (1 : G)).carrier} :
    (x : G) = 1 := by
  have hxmk : ConjClasses.mk (x : G) = ConjClasses.mk (1 : G) :=
    (ConjClasses.mem_carrier_iff_mk_eq).1 x.2
  rw [ConjClasses.mk_eq_mk_iff_isConj] at hxmk
  rcases isConj_iff.mp hxmk with ⟨g, hg⟩
  have h := congrArg (fun t : G => g⁻¹ * t * g) hg
  simpa [mul_assoc] using h

open scoped IsMulCommutative in
theorem step7_conj_mem_conjClass
    {G : Type u} [Group G] {c : ConjClasses G} {x : G}
    (hx : x ∈ c.carrier) (g : G) :
    g * x * g⁻¹ ∈ c.carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq] at hx ⊢
  rw [← hx]
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  refine ⟨g⁻¹, ?_⟩
  simp [mul_assoc]

open scoped IsMulCommutative in
theorem step7_inv_mem_conjClass_inv
    {G : Type u} [Group G] {z u : G}
    (hu : u ∈ (ConjClasses.mk z).carrier) :
    u⁻¹ ∈ (ConjClasses.mk z⁻¹).carrier := by
  have hmk : ConjClasses.mk u = ConjClasses.mk z :=
    (ConjClasses.mem_carrier_iff_mk_eq).1 hu
  rw [ConjClasses.mem_carrier_iff_mk_eq]
  rw [ConjClasses.mk_eq_mk_iff_isConj] at hmk ⊢
  rcases isConj_iff.mp hmk with ⟨g, hg⟩
  refine isConj_iff.mpr ⟨g, ?_⟩
  rw [← hg]
  simp [mul_assoc]

section

open Equiv Perm
variable {G : Type} [Group G] [Finite G]

end

section

variable {G : Type} [Group G]

theorem conj_mem_of_class {D : Set G} (hcl : ∃ d₀ : G, D = {g | IsConj d₀ g})
    (g x : G) (hx : x ∈ D) : g * x * g⁻¹ ∈ D := by
  obtain ⟨d₀, rfl⟩ := hcl
  have hx' : IsConj d₀ x := hx
  show IsConj d₀ (g * x * g⁻¹)
  exact hx'.trans (isConj_iff.2 ⟨g, rfl⟩)

theorem isConj_iff_inv_mul {a b : G} : IsConj a b ↔ ∃ g : G, g⁻¹ * a * g = b := by
  rw [isConj_iff]
  constructor <;> rintro ⟨c, hc⟩ <;> exact ⟨c⁻¹, by rwa [inv_inv]⟩

lemma sixA_isConj_conj {p q k : G} (h : IsConj p q) : IsConj p (k * q * k⁻¹) :=
  h.trans (isConj_iff.2 ⟨k, rfl⟩)

end

section

variable {G : Type} [Group G] [Finite G]

end

section

variable {G : Type} [Group G] {a : G} {p : G}

theorem fourB_isConj_iff {y : G} (hp : IsConj a p) : IsConj p y ↔ IsConj a y :=
  ⟨fun h => hp.trans h, fun h => hp.symm.trans h⟩

end

end

end CFSG
