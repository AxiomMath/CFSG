module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.FieldTheory.KummerExtension`

Lemmas about notions from `Mathlib.FieldTheory.KummerExtension` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open scoped Matrix
variable {L : Type} [Field L]

theorem tw6_prime_setup [IsAlgClosed L] {q : ℕ} (hq : (q : L) = 0) {p : ℕ} (hp : p.Prime)
    (hpq : (p : ℤ) ∣ (q : ℤ) ^ 2 - (q : ℤ) + 1) :
    (p : L) ≠ 0 ∧ (∃ ζ : Lˣ, IsPrimitiveRoot ζ p) ∧
      ((q : ℕ) : ZMod p) ^ 2 - (q : ZMod p) + 1 = 0 := by
  have hpL : (p : L) ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := hpq
    have h1 : (((q : ℤ) ^ 2 - (q : ℤ) + 1 : ℤ) : L) = 0 := by rw [hc]; push_cast; rw [h, zero_mul]
    push_cast at h1
    rw [hq] at h1
    norm_num at h1
  refine ⟨hpL, ?_, ?_⟩
  · have : NeZero (p : L) := ⟨hpL⟩
    have := IsSepClosed.hasEnoughRootsOfUnity L p
    obtain ⟨ζ₀, hζ₀⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L p
    refine ⟨(hζ₀.isUnit hp.ne_zero).unit, IsPrimitiveRoot.coe_units_iff.mp ?_⟩
    rw [IsUnit.unit_spec]
    exact hζ₀
  · have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hpq
    push_cast at h
    exact h

end

end CFSG
