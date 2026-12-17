module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Order
public import Init.Data.Nat.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.PropLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Field.TransferInstance`

Lemmas about notions from `Mathlib.Algebra.Field.TransferInstance` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_sq_sub_mul_add_sq_eq_neg_one {F : Type*} [Field F] [Finite F] (h3 : (3 : F) ≠ 0) :
    ∃ a b : F, a ^ 2 - a * b + b ^ 2 = -1 := by
  have : Fintype F := Fintype.ofFinite F
  by_cases h2 : ringChar F = 2
  ·
    refine ⟨1, 0, ?_⟩
    have h20 : (2 : F) = 0 := by
      have := (ringChar.spec F 2).mpr (by rw [h2])
      exact_mod_cast this
    have h : (-1 : F) = 1 := by
      rw [neg_eq_iff_add_eq_zero, one_add_one_eq_two, h20]
    rw [h]
    ring
  ·
    have hodd : Fintype.card F % 2 = 1 := by
      have h := (FiniteField.even_card_iff_char_two (F := F)).not.mp h2
      omega
    have h20 : (2 : F) ≠ 0 := Ring.two_ne_zero h2
    obtain ⟨u, v, huv⟩ := FiniteField.exists_root_sum_quadratic
      (f := Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 0)
      (g := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 4)
      (Polynomial.degree_quadratic one_ne_zero) (Polynomial.degree_quadratic h3) hodd
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, one_mul, zero_mul, add_zero] at huv
    refine ⟨(u + v) / 2, v, ?_⟩
    field_simp
    linear_combination huv

theorem finite_ringEquiv (F : Type) [Field F] [Finite F] : Finite (F ≃+* F) :=
  Finite.of_injective (fun σ : F ≃+* F => (σ : F → F)) DFunLike.coe_injective

theorem instFiniteRingEquiv (F : Type*) [Field F] [Finite F] : Finite (F ≃+* F) :=
  Finite.of_injective (fun τ : F ≃+* F => (τ : F → F)) (fun _ _ h => RingEquiv.ext (congrFun h))

section

open scoped commutatorElement Matrix
variable {F : Type} [Field F]

open Polynomial in
theorem exists_norm_eq_neg_one [Finite F] (h3 : (3 : F) ≠ 0) :
    ∃ s t : F, s ^ 2 - s * t + t ^ 2 = -1 := by
  have := Fintype.ofFinite F
  by_cases h2 : (2 : F) = 0
  · exact ⟨1, 0, by linear_combination h2⟩
  · have hodd : Fintype.card F % 2 = 1 := by
      have hne : ringChar F ≠ 2 := fun h => h2 (by
        have := (ringChar.spec F 2).2 (h ▸ dvd_rfl)
        exact_mod_cast this)
      exact FiniteField.odd_card_of_char_ne_two hne
    have hf : (X ^ 2 : F[X]).degree = 2 := degree_X_pow 2
    have hg : (C 3 * X ^ 2 + 1 : F[X]).degree = 2 := by
      compute_degree!
    obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
    refine ⟨a + b, 2 * b, ?_⟩
    simp at hab
    linear_combination hab

end

section

open scoped commutatorElement MatrixGroups
variable {F : Type*} [Field F]

theorem exists_sq_add_sq_eq [Finite F] (h2 : (2 : F) ≠ 0) (d : F) :
    ∃ a b : F, a ^ 2 + b ^ 2 = d := by
  have := Fintype.ofFinite F
  have hchar : ringChar F ≠ 2 := fun h => h2 (by
    have h' := CharP.cast_eq_zero F (ringChar F)
    rw [h] at h'
    simpa using h')
  have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  obtain ⟨a, b, hab⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.X ^ 2 - Polynomial.C d) (g := Polynomial.X ^ 2)
    (Polynomial.degree_X_pow_sub_C (by norm_num) d) (Polynomial.degree_X_pow 2) hodd
  refine ⟨a, b, ?_⟩
  simp at hab
  linear_combination hab

end

section

variable {K : Type} [Field K] [Finite K]

end

section

theorem isCyclic_units_of_finite (L : Type*) [Field L] [Finite L] : IsCyclic Lˣ := by
  infer_instance

theorem iterate_mem_of_stable {K : Type*} [Field K] (φ : K ≃+* K) (S : Finset K)
    (hφS : ∀ s ∈ S, φ s ∈ S) (i : ℕ) {a : K} (ha : a ∈ S) : φ^[i] a ∈ S := by
  induction i with
  | zero => exact ha
  | succ i ih => rw [Function.iterate_succ_apply']; exact hφS _ ih

section

open _root_.MonoidAlgebra
variable {k : Type*} [Field k] [Infinite k]

theorem exists_units_zpow_ne_one {z : ℤ} (hz : z ≠ 0) : ∃ t : kˣ, t ^ z ≠ 1 := by
  classical
  have hN : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hP : (Polynomial.X ^ z.natAbs - Polynomial.C (1 : k)) ≠ 0 :=
    Polynomial.X_pow_sub_C_ne_zero hN 1
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset
    (insert 0 (Polynomial.X ^ z.natAbs - Polynomial.C (1 : k)).roots.toFinset)
  rw [Finset.mem_insert, not_or, Multiset.mem_toFinset, Polynomial.mem_roots hP,
    Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hx
  obtain ⟨hx0, hx1⟩ := hx
  refine ⟨Units.mk0 x hx0, fun h => hx1 ?_⟩
  have hpow : (Units.mk0 x hx0) ^ (z.natAbs : ℤ) = 1 := by
    rcases Int.natAbs_eq z with hzN | hzN
    · rw [← hzN]
      exact h
    · have h' : (Units.mk0 x hx0) ^ (-(z.natAbs : ℤ)) = 1 := by
        rw [← hzN]
        exact h
      rwa [zpow_neg, inv_eq_one] at h'
  rw [zpow_natCast] at hpow
  have := congrArg Units.val hpow
  rwa [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at this

end

section

open scoped MatrixGroups
variable {F : Type} [Field F]

theorem exists_sq_add_sq_eq_neg_one [Finite F] : ∃ a b : F, a ^ 2 + b ^ 2 = -1 := by
  have : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩
  obtain ⟨a, b, hab⟩ := CharP.sq_add_sq F (ringChar F) (-1)
  exact ⟨a, b, by exact_mod_cast hab⟩

end

end

end CFSG
