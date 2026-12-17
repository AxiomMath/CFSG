module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.LinearCombination

namespace CFSG.LinearGroups
open Matrix
variable {K : Type*} [Field K]

public theorem eq_one_of_pow_char_pow_eq_one {p : ℕ} [Fact p.Prime] [CharP K p] {x : K} {k : ℕ}
    (h : x ^ p ^ k = 1) : x = 1 := by
  have : (x - 1) ^ p ^ k = 0 := by rw [sub_pow_char_pow, h, one_pow, sub_self]
  exact sub_eq_zero.mp (pow_eq_zero_iff (pow_ne_zero k (Fact.out : p.Prime).ne_zero) |>.mp this)

end CFSG.LinearGroups

namespace CFSG
variable {K : Type} [Field K]

public theorem neg_one_ne_one_units (h2 : (2 : K) ≠ 0) : (-1 : Kˣ) ≠ 1 := by
  intro h
  apply h2
  have h' := congrArg Units.val h
  simp only [Units.val_neg, Units.val_one] at h'
  linear_combination -h'

end CFSG

namespace CFSG.RankThree.PartTwo.Census
variable {K : Type} [Field K]

public theorem eq_one_of_mul_self_eq_one [CharP K 2] {x : K} (hx : x * x = 1) : x = 1 := by
  have : (x - 1) * (x - 1) = 0 := by
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    linear_combination hx - (x - 1) * h2
  have := mul_self_eq_zero.mp this
  exact sub_eq_zero.mp this

end CFSG.RankThree.PartTwo.Census

namespace CFSG
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem two_eq_zero_of_natCard (h4 : Nat.card F = 4) : (2 : F) = 0 := by
  have h1 : addOrderOf (1 : F) ∣ 4 := by
    have := addOrderOf_dvd_natCard (1 : F)
    rwa [h4] at this
  have h2 : (4 : ℕ) • (1 : F) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 h1
  have h3 : (4 : F) = 0 := by simpa using h2
  have h5 : (2 : F) * 2 = 0 := by rw [← h3]; norm_num
  exact mul_self_eq_zero.1 h5

end CFSG

namespace CFSG.RankThree.PartOne.S15K
variable {K : Type} [Field K]

public theorem exists_pow_four_eq [Finite K] [CharP K 2] (c : K) : ∃ μ : K, μ ^ 4 = c := by
  have h2 : Function.Surjective (fun x : K => x ^ 2) := by
    refine Finite.surjective_of_injective ?_
    intro a b hab
    exact frobenius_inj K 2 (by simpa [frobenius_def] using hab)
  obtain ⟨y, hy⟩ := h2 c
  obtain ⟨μ, hμ⟩ := h2 y
  refine ⟨μ, ?_⟩
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]
  simpa [hμ] using hy

end CFSG.RankThree.PartOne.S15K
