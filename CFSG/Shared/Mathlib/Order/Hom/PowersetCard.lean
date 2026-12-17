module

public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
import CFSG.Mathlib.Order.Hom.PowersetCard
import Mathlib.Order.CompletePartialOrder

namespace CFSG.EvenSporadicStandard.M22Std.P21L52
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Field K] [Finite K]

public theorem scalars_eq_bot (hK : Nat.card K = 2) (n : ℕ) : scalars n K = ⊥ := by
  rw [eq_bot_iff]
  rintro A ⟨c, -, hA⟩
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [hA, unit_eq_one_of_card_two hK c]
  simp

end CFSG.EvenSporadicStandard.M22Std.P21L52

namespace CFSG.RankThree.PartTwo.Sec21.Hering214
open CFSG
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
public theorem _root_.CFSG.StandardType.ggOmW6dB_ringEquiv_eq_one (hK : Nat.card K = 2) (σ : K ≃+* K) : σ = 1 := by
  ext x
  rcases eq_zero_or_eq_one_of_card hK x with rfl | rfl
  · simp
  · simp

end CFSG.RankThree.PartTwo.Sec21.Hering214

namespace CFSG.SeitzReduction.LinearPilot
open Subgroup
open Matrix
open CFSG.LocalAnalysis.ComponentInitial
open scoped commutatorElement
variable {n : ℕ}

public theorem proj_injective_of_card_two {K : Type*} [Field K] (hK : Nat.card K = 2) :
    Function.Injective (LinearFlag.proj n K) := by
  rw [injective_iff_map_eq_one]
  intro A hA
  rw [LinearFlag.proj_eq_one_iff, LinearFlag.mem_scalars] at hA
  obtain ⟨c, -, hc⟩ := hA
  have hc1 : (c : K) = 1 := omegaTwo_eq_one_of_ne_zero hK c.ne_zero
  apply Subtype.ext
  change (A : Matrix (Fin n) (Fin n) K) = 1
  rw [hc, hc1, map_one]

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.OddStandard.Seitz77

public theorem ringAut_mul_self_eq_one {k : Type} [Field k] (hk : Nat.card k = 4) (σ : k ≃+* k) :
    σ * σ = 1 := by
  have key : ∀ x : k, σ x = x ∨ σ x = x ^ 2 := by
    intro x
    by_cases h0 : x = 0
    · left
      simp [h0]
    by_cases h1 : x = 1
    · left
      simp [h1]
    have hx2 := sq_add_self_add_one hk h0 h1
    have hy : (σ x) ^ 2 + σ x + 1 = 0 := by
      have := congrArg σ hx2
      simpa only [map_add, map_pow, map_one, map_zero] using this
    have : (σ x - x) * (σ x - x ^ 2) = 0 := by linear_combination hy + (x - 1 - σ x) * hx2
    rcases mul_eq_zero.1 this with h | h
    · left
      exact sub_eq_zero.1 h
    · right
      exact sub_eq_zero.1 h
  ext x
  rw [RingAut.mul_apply, RingAut.one_apply]
  rcases key x with h | h
  · rw [h, h]
  · rw [h, map_pow, h, ← pow_mul]
    exact pow_four_eq_self_of_card_four hk x

end CFSG.OddStandard.Seitz77

namespace CFSG.Quasithin.F420
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Matrix
variable {K : Type} [Field K] [Finite K]

public theorem scalars_three_eq_bot (hK : Nat.card K = 3) : scalars 3 K = ⊥ := by
  rw [eq_bot_iff]
  rintro A ⟨c, hc, hA⟩
  have h2 := two_ne_zero_of_card_three hK
  have hc1 : (c : K) = 1 := by
    have hc3 : (c : K) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hc, Units.val_one]
    rcases eq_zero_or_one_or_neg_one hK (c : K) with h | h | h
    · rw [h] at hc3
      norm_num at hc3
    · exact h
    · exfalso
      rw [h] at hc3
      apply h2
      linear_combination -hc3
  rw [Subgroup.mem_bot]
  ext i j
  rw [hA, hc1, map_one]
  rfl

end CFSG.Quasithin.F420
