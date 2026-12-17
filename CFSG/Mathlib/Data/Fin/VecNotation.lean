module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FinCases
public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Function
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.Defs

/-!
# Supplementary lemmas for `Mathlib.Data.Fin.VecNotation`

Lemmas about notions from `Mathlib.Data.Fin.VecNotation` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem eta_vec {R : Type*} (v : Fin 3 → R) : v = ![v 0, v 1, v 2] := by
  ext i
  fin_cases i <;> rfl

theorem forall_vec3 {α : Type*} {P : α → Prop} {a b c : α} (ha : P a) (hb : P b) (hc : P c) :
    ∀ i, P (![a, b, c] i) := by
  intro i
  fin_cases i
  exacts [ha, hb, hc]

theorem injective_five {X : Type*} {a b c d e : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e)
    (hde : d ≠ e) : Function.Injective ![a, b, c, d, e] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> first
    | exact hab hij | exact hab hij.symm | exact hac hij | exact hac hij.symm
    | exact had hij | exact had hij.symm | exact hae hij | exact hae hij.symm
    | exact hbc hij | exact hbc hij.symm | exact hbd hij | exact hbd hij.symm
    | exact hbe hij | exact hbe hij.symm | exact hcd hij | exact hcd hij.symm
    | exact hce hij | exact hce hij.symm | exact hde hij | exact hde hij.symm

theorem injective_six {β : Type*} {a b c d e f : β} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
    (h4 : a ≠ e) (h5 : a ≠ f) (h6 : b ≠ c) (h7 : b ≠ d) (h8 : b ≠ e) (h9 : b ≠ f)
    (h10 : c ≠ d) (h11 : c ≠ e) (h12 : c ≠ f) (h13 : d ≠ e) (h14 : d ≠ f) (h15 : e ≠ f) :
    Function.Injective ![a, b, c, d, e, f] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem range_two {α : Type*} (a b : α) : Set.range ![a, b] = {a, b} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

theorem vec_eq {M : Type*} (f : Fin 2 → M) : f = ![f 0, f 1] := by
  funext i
  fin_cases i <;> rfl

section

theorem injective_vec_two {α : Type*} {i j : α} (hij : i ≠ j) : Function.Injective ![i, j] := by
  intro x y hxy
  fin_cases x <;> fin_cases y <;> simp_all [eq_comm]

theorem k328r2p_vec3 {F : Type} (a : F) (i : Fin 3) : (![a, a, a] : Fin 3 → F) i = a := by
  fin_cases i <;> rfl

theorem range_five {α : Type*} (a b c d e : α) :
    Set.range ![a, b, c, d, e] = {a, b, c, d, e} := by
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons_cons_empty,
    Set.singleton_union, Set.singleton_union, Set.singleton_union]

theorem range_three {α : Type*} (x y z : α) : Set.range ![x, y, z] = {x, y, z} := by
  rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]

theorem vec3_eq_snoc {M : Type*} (a b c : M) : ![a, b, c] = Fin.snoc ![a, b] c := by
  funext i
  fin_cases i <;> rfl

section

open Matrix
variable {K : Type} [Field K]

omit [Field K] in
theorem injective_vec3 {p q r : K} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Function.Injective ![p, q, r] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | exact absurd hij ‹_› | exact absurd hij.symm ‹_›

end

end

end CFSG
