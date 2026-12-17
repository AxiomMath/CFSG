module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import CFSG.Open.StatedCenterThree
import CFSG.Mathlib.Algebra.CharP.Invertible
import CFSG.Mathlib.Algebra.Field.Defs

public section

namespace CFSG.RankThree.PartTwo.Sec21.Item224KFactsProof.SL3Mat

open Matrix

variable {K : Type*} [Field K]

theorem exists_scalar_of_commute {M : Matrix (Fin 3) (Fin 3) K}
    (h : ∀ g : SpecialLinearGroup (Fin 3) K, M * (g : Matrix (Fin 3) (Fin 3) K) = g * M) :
    ∃ c : K, M = scalar (Fin 3) c := by
  have hM : M ∈ Set.range (scalar (Fin 3) : K →+* Matrix (Fin 3) (Fin 3) K) := by
    rw [Matrix.mem_range_scalar_iff_commute_transvectionStruct]
    intro t
    exact (h ⟨t.toMatrix, t.det⟩).symm
  obtain ⟨c, hc⟩ := hM
  exact ⟨c, hc.symm⟩

@[expose] def cycMat : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

@[expose] def cycInvMat : Matrix (Fin 3) (Fin 3) K := !![0, 1, 0; 0, 0, 1; 1, 0, 0]

theorem cycMat_mul_cycInvMat : (cycMat : Matrix (Fin 3) (Fin 3) K) * cycInvMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycMat, cycInvMat, Matrix.mul_apply, Fin.sum_univ_three]

theorem det_cycMat : (cycMat : Matrix (Fin 3) (Fin 3) K).det = 1 := by
  simp [cycMat, det_fin_three]

@[expose] def cyc : SpecialLinearGroup (Fin 3) K := ⟨cycMat, det_cycMat⟩

theorem cyc_coe : ((cyc : SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = cycMat :=
  rfl

theorem cyc_inv_coe :
    ((cyc⁻¹ : SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = cycInvMat := by
  have h : (cyc : SpecialLinearGroup (Fin 3) K) * ⟨cycInvMat, by
      simp [cycInvMat, det_fin_three]⟩ = 1 :=
    Subtype.ext (by
      change (cycMat : Matrix (Fin 3) (Fin 3) K) * cycInvMat = 1
      exact cycMat_mul_cycInvMat)
  rw [inv_eq_of_mul_eq_one_right h]

theorem cycInvMat_transpose : (cycInvMat : Matrix (Fin 3) (Fin 3) K)ᵀ = cycMat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cycMat, cycInvMat]

theorem cycMat_mul_diagonal (a b c : K) :
    (cycMat : Matrix (Fin 3) (Fin 3) K) * diagonal ![a, b, c] = diagonal ![c, a, b] * cycMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycMat, Matrix.mul_apply, diagonal_apply]

theorem cycMat_mulVec_single (i : Fin 3) (r : K) :
    (cycMat : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single i r = Pi.single (i + 1) r := by
  ext k
  fin_cases i <;> fin_cases k <;> simp [cycMat, mulVec, dotProduct, Fin.sum_univ_three]

theorem eq_scalar_of_diagonal_commute_cyc {d : Fin 3 → K}
    (h : diagonal d * cycMat = cycMat * diagonal d) : d 0 = d 1 ∧ d 1 = d 2 := by
  have e10 := congrFun (congrFun h 1) 0
  have e21 := congrFun (congrFun h 2) 1
  simp [cycMat, Matrix.mul_apply, diagonal_apply] at e10 e21
  exact ⟨e10.symm, e21.symm⟩

theorem mem_center_iff_scalar {z : SpecialLinearGroup (Fin 3) K} :
    z ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K) ↔
      ∃ r : K, r ^ 3 = 1 ∧ (z : Matrix (Fin 3) (Fin 3) K) = scalar (Fin 3) r := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Fintype.card_fin]
  exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩⟩

@[expose] def scalarSL (r : K) (hr : r ^ 3 = 1) : SpecialLinearGroup (Fin 3) K :=
  ⟨scalar (Fin 3) r, by
    rw [scalar_apply, det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hr]⟩

theorem scalarSL_coe (r : K) (hr : r ^ 3 = 1) :
    ((scalarSL r hr : SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      scalar (Fin 3) r :=
  rfl

theorem scalarSL_mem_center (r : K) (hr : r ^ 3 = 1) :
    scalarSL r hr ∈ Subgroup.center (SpecialLinearGroup (Fin 3) K) :=
  mem_center_iff_scalar.mpr ⟨r, hr, rfl⟩

theorem eq_one_of_diagonal_sq [CharP K 2] {g : SpecialLinearGroup (Fin 3) K}
    (hg : (g : Matrix (Fin 3) (Fin 3) K) = diagonal fun i => g i i) (h2 : g ^ 2 = 1) : g = 1 := by
  have hm := congrArg (fun h : SpecialLinearGroup (Fin 3) K => (h : Matrix (Fin 3) (Fin 3) K)) h2
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one] at hm
  rw [hg, diagonal_pow] at hm
  have hi : ∀ i : Fin 3, g i i = 1 := fun i => by
    have := congrFun (congrFun hm i) i
    rw [diagonal_apply_eq, one_apply_eq] at this
    exact gmb_eq_one_of_sq_eq_one this
  apply Subtype.ext
  rw [hg, Matrix.SpecialLinearGroup.coe_one]
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [diagonal_apply_eq, hi, one_apply_eq]
  · rw [diagonal_apply_ne _ hij, one_apply_ne hij]

end CFSG.RankThree.PartTwo.Sec21.Item224KFactsProof.SL3Mat
