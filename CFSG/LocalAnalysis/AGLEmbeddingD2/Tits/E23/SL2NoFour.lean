module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.LinearCombination
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.LinearAlgebra.Matrix.Kronecker
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.AGLEmbeddingD2.Tits.E23

theorem sl2_trace_fin_two {F : Type} [Field F] (M : Matrix (Fin 2) (Fin 2) F) :
    Matrix.trace M = M 0 0 + M 1 1 := by
  simp [Matrix.trace]

theorem sl2_mul_self_eq_one_of_pow_four {F : Type} [Field F] [CharP F 2]
    (M : Matrix (Fin 2) (Fin 2) F) (hM : M.det = 1) (h4 : M * M * (M * M) = 1) :
    M * M = 1 := by
  have hc2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have hCH := sq_eq M hM
  set t : F := Matrix.trace M with ht
  have hA : (t • M - 1) * (t • M - 1) = 1 := by
    rw [← hCH]
    exact h4
  have e : (t • M - 1) * (t • M - 1) = t • t • (M * M) - (t • M + t • M) + 1 := by
    simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.one_mul, Matrix.mul_one]
    abel
  rw [e, ← two_smul F (t • M), hc2, zero_smul, sub_zero, hCH] at hA
  have hkey : t • t • (t • M - 1) = 0 := by
    simpa using hA
  have htr := congrArg Matrix.trace hkey
  simp [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, hc2] at htr
  rw [← ht] at htr
  have ht0 : t = 0 := by simpa using htr
  rw [hCH, ht0, zero_smul, zero_sub, neg_eq_iff_add_eq_zero]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [one_add_one_eq_two, hc2]
  · simp [hij]

theorem isEmpty_mulEquiv_perm_sl2 {F : Type} [Field F] [CharP F 2] {m : ℕ} (hm : 4 ≤ m) :
    IsEmpty (Equiv.Perm (Fin m) ≃* Matrix.SpecialLinearGroup (Fin 2) F) := by
  refine ⟨fun φ => ?_⟩
  obtain ⟨σ, hσ⟩ := perm_fin_exists_orderOf_four hm
  have h4 : σ ^ 4 = 1 := by
    rw [← hσ]
    exact pow_orderOf_eq_one σ
  have hφ4 : (φ σ) ^ 4 = 1 := by
    rw [← map_pow, h4, map_one]
  have hφ2 : (φ σ) ^ 2 = 1 := sq_eq_one_of_pow_four_eq_one _ hφ4
  have hσ2 : σ ^ 2 = 1 := φ.injective (by rw [map_pow, hφ2, map_one])
  have hdvd : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one hσ2
  rw [hσ] at hdvd
  norm_num at hdvd

end CFSG.AGLEmbeddingD2.Tits.E23

end
