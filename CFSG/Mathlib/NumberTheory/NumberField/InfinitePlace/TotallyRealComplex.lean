module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Int.Basic
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.GroupTheory.Nilpotent

/-!
# Supplementary lemmas for `Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex`

Lemmas about notions from `Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open QuadraticMap
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}

theorem ne_zero_of_map_eq_one {u : V} (hu : Q u = 1) : u ≠ 0 := by
  rintro rfl
  rw [QuadraticMap.map_zero] at hu
  exact zero_ne_one hu

end

section

lemma ct_tya_refl_eq_of_smul {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    (Q : QuadraticForm (ZMod 3) V) {u v w : V} (hu : Q u ≠ 0) {c : ZMod 3} (hc : c ≠ 0)
    (hvu : v = c • u) :
    w - (QuadraticMap.polar Q u w / Q u) • u
      = w - (QuadraticMap.polar Q v w / Q v) • v := by
  have hu0 : u ≠ 0 := fun h => hu (by simp [h])
  subst hvu
  rw [QuadraticMap.map_smul, QuadraticMap.polar_smul_left, smul_smul]
  congr 1
  rw [smul_left_inj hu0]
  field_simp [hc, hu]
  ring

lemma transportC_polar {V V' : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup V'] [Module (ZMod 2) V'] {q : QuadraticForm (ZMod 2) V}
    {q' : QuadraticForm (ZMod 2) V'} (a : V ≃ₗ[ZMod 2] V') (hq : ∀ u, q' (a u) = q u) :
    ∀ x y : V, QuadraticMap.polar q' (a x) (a y) = QuadraticMap.polar q x y := by
  intro x y
  rw [QuadraticMap.polar, QuadraticMap.polar, ← map_add, hq, hq, hq]

section

open QuadraticMap
variable {U : Type} [AddCommGroup U] [Module (ZMod 2) U] {q : QuadraticForm (ZMod 2) U}

theorem polar_self_YU (x : U) : polar q x x = 0 := by
  rw [polar_self, two_nsmul]
  exact ZModModule.add_self _

end

section

open QuadraticMap
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

theorem polar_map_YL {Q : QuadraticForm (ZMod 2) V} {e : V ≃ₗ[ZMod 2] V}
    (he : ∀ v, Q (e v) = Q v) (u v : V) : polar Q (e u) (e v) = polar Q u v := by
  simp only [polar, ← map_add, he]

theorem polar_self_zmod (q : QuadraticForm (ZMod 2) V) (x : V) : polar q x x = 0 := by
  rw [polar_self, two_nsmul, ZModModule.add_self]

end

section

open QuadraticMap
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (q : QuadraticForm (ZMod 2) V)

theorem q_add (x y : V) : q (x + y) = q x + q y + polar q x y := by
  rw [polar]
  ring

end

section

open QuadraticMap
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}

omit [FiniteDimensional (ZMod 2) V] in
theorem polar_eq_zero_imp (hQ : (polarBilin Q).Nondegenerate) :
    ∀ x, (∀ y, polar Q x y = 0) → x = 0 :=
  fun x hx => hQ.1 x fun y => by rw [polarBilin_apply_apply]; exact hx y

end

section

open QuadraticMap
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {q : QuadraticForm (ZMod 2) V}

theorem polar_self_YR (x : V) : polar q x x = 0 := by
  rw [QuadraticMap.polar_self, two_nsmul]
  exact CharTwo.add_self_eq_zero _

end

section

open Submodule QuadraticMap
variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {q : QuadraticForm (ZMod 2) E} {U : Submodule (ZMod 2) E}

theorem polar_eq_zero_of_mem (hU : ∀ u ∈ U, q u = 0) {u v : E} (hu : u ∈ U) (hv : v ∈ U) :
    polar q u v = 0 := by
  rw [polar, hU _ (add_mem hu hv), hU u hu, hU v hv, sub_zero, sub_zero]

end

end

end CFSG
