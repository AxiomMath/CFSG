module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.RingTheory.ZMod.Torsion`

Lemmas about notions from `Mathlib.RingTheory.ZMod.Torsion` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Polynomial Module
variable {K : Type} [Field K] [Finite K] {g : K[X]} [Fact (Irreducible g)] {p : ℕ} [Fact p.Prime]

omit [Finite K] in
theorem root_pow_val_ne_one (hprim : IsPrimitiveRoot (AdjoinRoot.root g) p) {a : ZMod p}
    (ha : a ≠ 0) : AdjoinRoot.root g ^ a.val ≠ 1 := by
  intro h
  apply ha
  have h1 := (hprim.pow_eq_one_iff_dvd _).mp h
  rw [← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff _ _).mpr h1]

end

section

theorem e6TwoLangComp_zmod_eq_of_zpow_eq {G : Type*} [CommGroup G] {x : G} (hx : IsPrimitiveRoot x 3)
    {A B : ℤ} (h : x ^ A = x ^ B) : (A : ZMod 3) = (B : ZMod 3) := by
  have hdvd : (3 : ℤ) ∣ A - B := by
    apply (hx.zpow_eq_one_iff_dvd (A - B)).1
    rw [zpow_sub, h, mul_inv_cancel]
  have h0 : ((A - B : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (A - B) 3).2 hdvd
  rw [Int.cast_sub, sub_eq_zero] at h0
  exact h0

end

end CFSG
