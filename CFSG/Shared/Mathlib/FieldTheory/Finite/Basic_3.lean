module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.RankThree.GF2n.Smith81.D2
open scoped MatrixGroups
variable {K : Type*} [Field K]

public theorem exists_smul_of_det_zero {c c' : Fin 2 → K} (hc : c ≠ 0)
    (h : c 0 * c' 1 - c 1 * c' 0 = 0) : ∃ s : K, c' = s • c := by
  by_cases h0 : c 0 = 0
  · have h1 : c 1 ≠ 0 := by
      intro h1
      apply hc
      funext i
      fin_cases i <;> simp [h0, h1]
    have h2 : c' 0 = 0 := by
      rw [h0] at h
      have : c 1 * c' 0 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp this).resolve_left h1
    refine ⟨c' 1 / c 1, ?_⟩
    funext i
    fin_cases i
    · simp [h2, h0]
    · simp [div_mul_cancel₀ _ h1]
  · refine ⟨c' 0 / c 0, ?_⟩
    funext i
    fin_cases i
    · simp [div_mul_cancel₀ _ h0]
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination h

end CFSG.RankThree.GF2n.Smith81.D2

namespace CFSG.HardMathSupport.Solomon.Proving

public theorem pow_four_eq_self (K : Type) [Field K] [Finite K] (hK : Nat.card K = 4) (x : K) :
    x ^ 4 = x := by
  have := Fintype.ofFinite K
  have h := FiniteField.pow_card x
  rw [← Nat.card_eq_fintype_card, hK] at h
  exact h

end CFSG.HardMathSupport.Solomon.Proving

namespace CFSG

public lemma gl2t_two_eq_zero (K : Type) [Field K] [Finite K] (hK : Nat.card K = 4) :
    (2 : K) = 0 := by
  have : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card]; exact hK
  have h4 : ((Fintype.card K : ℕ) : K) = 0 := Nat.cast_card_eq_zero K
  rw [hc] at h4
  have h4' : (4 : K) = 0 := by exact_mod_cast h4
  have h22 : (2 : K) * 2 = 0 := by linear_combination h4'
  rcases mul_eq_zero.mp h22 with h | h <;> exact h

end CFSG
