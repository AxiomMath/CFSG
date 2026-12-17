module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Supplementary lemmas for `Mathlib.Analysis.Complex.Norm`

Lemmas about notions from `Mathlib.Analysis.Complex.Norm` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_hom_units {E : Type*} [CommGroup E] [Finite E] :
    Nat.card (E →* ℂˣ) = Nat.card E := by
  have : NeZero (Monoid.exponent E) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity E ℂ

section

lemma rootOfUnity_norm_eq_one
    {z : ℂ} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = 1) :
    ‖z‖ = 1 := by
  have hpow : ‖z‖ ^ n = (1 : ℝ) := by
    simpa [hz] using (norm_pow z n).symm
  have habs_pow : |(‖z‖ : ℝ) ^ n| = 1 := by simp [hpow]
  have habs : |(‖z‖ : ℝ)| = 1 := (abs_pow_eq_one ‖z‖ hn).mp habs_pow
  simpa [abs_of_nonneg (norm_nonneg z)] using habs

end

end CFSG
