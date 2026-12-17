module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Init.Core
public import Init.Data.Function
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Equiv.Defs`

Lemmas about notions from `Mathlib.Algebra.Group.Equiv.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem asc_mul_comm_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) {k : B}
    (h : ∀ x : A, e.symm k * x = x * e.symm k) (x : B) : k * x = x * k := by
  have := congrArg e (h (e.symm x))
  simpa using this

theorem exists_noncomm_of_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (h : ∃ a b : B, a * b ≠ b * a) : ∃ a b : A, a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨e.symm a, e.symm b, fun h' => hab ?_⟩
  simpa using congrArg e h'

theorem isMulCommutative_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (hB : IsMulCommutative B) : IsMulCommutative A :=
  ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul]; exact hB.is_comm.comm _ _)⟩⟩

theorem nonab_of_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (h : ∃ a b : A, a * b ≠ b * a) : ∃ a b : B, a * b ≠ b * a := by
  obtain ⟨a, b, hab⟩ := h
  exact ⟨e a, e b, fun h' => hab (e.injective (by rw [map_mul, map_mul]; exact h'))⟩

theorem nonempty_mulEquiv_of_subsingleton {M N : Type*} [Group M] [Group N] [Subsingleton M]
    [Subsingleton N] : Nonempty (M ≃* N) :=
  ⟨{ toFun := fun _ => 1
     invFun := fun _ => 1
     left_inv := fun _ => Subsingleton.elim _ _
     right_inv := fun _ => Subsingleton.elim _ _
     map_mul' := fun _ _ => (mul_one 1).symm }⟩

theorem not_comm_of_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (hH : ¬ IsMulCommutative H) : ¬ IsMulCommutative G := by
  intro hG
  apply hH
  exact ⟨⟨fun a b => by
    have := hG.is_comm.comm (e.symm a) (e.symm b)
    have h2 := congrArg e this
    simpa using h2⟩⟩

section

theorem bijective_pow_of_mulEquiv {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) {n : ℕ} (h : Function.Bijective (fun a : A => a ^ n)) :
    Function.Bijective (fun b : B => b ^ n) := by
  constructor
  · intro x y hxy
    apply e.symm.injective
    apply h.1
    apply e.injective
    simpa using hxy
  · intro y
    obtain ⟨a, ha⟩ := h.2 (e.symm y)
    refine ⟨e a, ?_⟩
    change (e a) ^ n = y
    have ha' : a ^ n = e.symm y := by simpa using ha
    rw [← map_pow e a n, ha', e.apply_symm_apply]

theorem comm_of_equiv_comm {P M : Type*} [Group P] [CommGroup M] (e : P ≃* M) (a b : P) :
    a * b = b * a := by
  apply e.injective
  rw [map_mul, map_mul, mul_comm]

theorem injective_toMonoidHom_cs5 {G G' : Type} [Group G] [Group G'] (e : G ≃* G') :
    Function.Injective e.toMonoidHom := e.injective

theorem map_ne_iff {G G' : Type} [Group G] [Group G'] (e : G ≃* G') (x y : G) :
    e x ≠ e y ↔ x ≠ y := by
  simp only [ne_eq, e.injective.eq_iff]

theorem not_isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (h : ∃ a b : G, a * b ≠ b * a) : ¬ IsMulCommutative H := by
  rintro ⟨hc⟩
  obtain ⟨a, b, hab⟩ := h
  exact hab (e.injective (by rw [map_mul, map_mul]; exact hc.comm _ _))

end

end CFSG
