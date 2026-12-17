module

public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Classical
public import Init.Core
public import Init.Data.Nat.Basic
public import Init.Data.Zero

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.Torsion.Field`

Lemmas about notions from `Mathlib.Algebra.Module.Torsion.Field` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem coeff_eq_of_smul_eq {E V : Type} [Field E] [AddCommGroup V] [Module E V] {v : V}
    (hv : v ≠ 0) {e e' : E} (h : e • v = e' • v) : e = e' := by
  by_contra hne
  apply hv
  have : (e - e') • v = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 this with h0 | h0
  · exact absurd (sub_eq_zero.1 h0) hne
  · exact h0

section

theorem eq_zero_of_eq_neg {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (h2 : (2 : K) ≠ 0) {v : E} (h : v = -v) : v = 0 := by
  have hsum : (2 : K) • v = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel v
  exact (smul_eq_zero.mp hsum).resolve_left h2

lemma spUFix_pair_independent {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {x y : V} (hx0 : x ≠ 0) (hy : ∀ c : F, y ≠ c • x) :
    ∀ s t : F, s • x + t • y = 0 → s = 0 ∧ t = 0 := by
  intro s t hst
  by_cases ht : t = 0
  · rw [ht, zero_smul, add_zero] at hst
    refine ⟨?_, ht⟩
    rcases smul_eq_zero.mp hst with h | h
    · exact h
    · exact absurd h hx0
  · have h1 : t • y = -(s • x) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]
      exact hst
    have hty : y = (-(t⁻¹ * s)) • x := by
      calc y = t⁻¹ • (t • y) := (inv_smul_smul₀ ht y).symm
        _ = t⁻¹ • (-(s • x)) := by rw [h1]
        _ = -(t⁻¹ • (s • x)) := by rw [smul_neg]
        _ = -((t⁻¹ * s) • x) := by rw [smul_smul]
        _ = (-(t⁻¹ * s)) • x := by rw [neg_smul]
    exact absurd hty (hy _)

end

end CFSG
