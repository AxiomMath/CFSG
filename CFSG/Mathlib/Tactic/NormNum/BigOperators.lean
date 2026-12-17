module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Tactic.NormNum.BigOperators`

Lemmas about notions from `Mathlib.Tactic.NormNum.BigOperators` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_ne_zero_ne_one_of_four {K : Type} [Field K] (h4 : ∃ s : Finset K, s.card = 4) :
    ∃ l : K, l ≠ 0 ∧ l ≠ 1 := by
  classical
  obtain ⟨s, hs⟩ := h4
  by_contra hcon
  push Not at hcon
  have hsub : s ⊆ {0, 1} := fun x _ => by
    by_cases h0 : x = 0
    · simp [h0]
    · simp [hcon x h0]
  have := (Finset.card_le_card hsub).trans Finset.card_le_two
  omega

theorem sum_smul_single {κ : Type} [Fintype κ] [DecidableEq κ] (n : κ → ℤ) :
    (∑ k, n k • (Pi.single k 1 : κ → ℤ)) = n := by
  ext i
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

section

open Matrix Subgroup
variable {F : Type} [Field F]

theorem isSquare_mul_of_not [Finite F] {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxs : ¬ IsSquare x) (hys : ¬ IsSquare y) : IsSquare (x * y) := by
  classical
  have := Fintype.ofFinite F
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hx hy), map_mul,
    quadraticChar_neg_one_iff_not_isSquare.2 hxs, quadraticChar_neg_one_iff_not_isSquare.2 hys]
  norm_num

end

section

open scoped commutatorElement
variable {F : Type} [Field F] {p : ℕ}

theorem sum_range_pow_eq_zero {θ : F} (hθ : θ ^ p = 1) (hθ1 : θ ≠ 1) :
    ∑ j ∈ Finset.range p, θ ^ j = 0 := by
  have h := geom_sum_mul θ p
  rw [hθ, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hθ1)

end

section

open scoped commutatorElement
variable {K : Type} [Field K]

theorem exists_unit_ne_one (hK : ∃ s : Finset K, s.card = 4) : ∃ u : Kˣ, (u : K) ≠ 1 := by
  classical
  obtain ⟨s, hs⟩ := hK
  by_contra h
  push Not at h
  have hsub : s ⊆ ({0, 1} : Finset K) := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have := h (Units.mk0 x hx0)
      simpa using Or.inr this
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_le_two (a := (0 : K)) (b := 1)
  omega

end

section

section

open Matrix
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
theorem s16k_prod_update₂ {ι : Type} [Fintype ι] [DecidableEq ι] {i j : ι}
    (hij : i ≠ j) (c d : K) :
    ∏ k, Function.update (Function.update (1 : ι → K) i c) j d k = c * d := by
  classical
  rw [Finset.prod_update_of_mem (s := Finset.univ) (i := j)
    (f := Function.update (1 : ι → K) i c) (b := d) (Finset.mem_univ j)]
  rw [Finset.prod_update_of_mem (s := Finset.univ \ {j}) (i := i)
    (f := (1 : ι → K)) (b := c) (by simpa using hij)]
  simp [mul_comm]

end

end

end CFSG
