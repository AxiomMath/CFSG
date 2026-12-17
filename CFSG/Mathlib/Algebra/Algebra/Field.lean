module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Function
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Algebra.Field`

Lemmas about notions from `Mathlib.Algebra.Algebra.Field` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

variable {F : Type} {K : Type} [Field F] [Field K] [Algebra F K]

theorem two_ne_zero_of (h2 : (2 : F) ≠ 0) : (2 : K) ≠ 0 := by
  intro h
  exact h2 ((algebraMap F K).injective (by rw [map_ofNat, map_zero]; exact h))

end

section

variable {k : Type} {K : Type} [Field k] [Field K] [Algebra k K]

set_option linter.unusedSectionVars false in
theorem pow_fix (σ : K ≃+* K)
    (hfix : ∀ c : k, σ (algebraMap k K c) = algebraMap k K c) (n : ℕ) (c : k) :
    (σ.toRingHom ^ n) (algebraMap k K c) = algebraMap k K c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', RingHom.coe_mul, Function.comp_apply, ih]; exact hfix c

end

section

lemma algebraMap_injective_of_field {K K' : Type} [Field K] [Field K'] [Algebra K K'] :
    Function.Injective (algebraMap K K') := by
  intro a b hab
  by_contra hne
  have hne0 : a - b ≠ 0 := sub_ne_zero.mpr hne
  have h0 : algebraMap K K' (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have h1 : (1 : K') = 0 := by
    calc (1 : K') = algebraMap K K' 1 := (map_one (algebraMap K K')).symm
      _ = algebraMap K K' ((a - b) * (a - b)⁻¹) := by rw [mul_inv_cancel₀ hne0]
      _ = algebraMap K K' (a - b) * algebraMap K K' ((a - b)⁻¹) :=
            map_mul (algebraMap K K') (a - b) ((a - b)⁻¹)
      _ = 0 := by rw [h0, zero_mul]
  exact one_ne_zero h1

section

variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R]

theorem pow_mul_eq_smul_mul_pow {h w : R} {s : K}
    (hw : h * w = s • (w * h)) (k : ℕ) :
    h ^ k * w = s ^ k • (w * h ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_assoc, ih, Algebra.mul_smul_comm, ← mul_assoc, hw,
      Algebra.smul_mul_assoc, ← mul_assoc]
    rw [smul_smul, mul_assoc, mul_comm s (s ^ k), ← pow_succ, ← pow_succ']

end

end

end CFSG
