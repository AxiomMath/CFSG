module

public import CFSG.LieType.Universal.SpecialLinearRoots
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal
open Matrix

public theorem gSLr_map_conj (m : ℕ) (F : Type) [Field F]
    {i j : Fin (m + 1)} (hij : i ≠ j)
    {β : Fin m → ℤ} (hroot : SpecialLinear.toStd m β = Pi.single i 1 - Pi.single j 1)
    (u : Matrix.SpecialLinearGroup (Fin (m + 1)) F)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (hconj : ∀ c : F, (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        (1 + c • Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1)) *
        ((u⁻¹ : Matrix.SpecialLinearGroup (Fin (m + 1)) F) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F) = 1 + c • M) :
    (((SpecialLinear.rootGroup m F β).map (MulAut.conj u).toMonoidHom).map
        Matrix.SpecialLinearGroup.toGL) =
      Subgroup.closure {g : GL (Fin (m + 1)) F | ∃ c : F,
        (g : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = 1 + c • M} := by
  rw [SpecialLinear.rootGroup_eq m F hij hroot]
  apply le_antisymm
  · rintro g ⟨x, hx, rfl⟩
    change x ∈ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj u))
      (SpecialLinear.rootSubgroup m F hij) at hx
    rw [Subgroup.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [SpecialLinear.mem_rootSubgroup] at hy
    obtain ⟨c, rfl⟩ := hy
    refine Subgroup.subset_closure ⟨c, ?_⟩
    have hcoe : ((Matrix.SpecialLinearGroup.toGL
        ((MulAut.conj u) (Matrix.SpecialLinearGroup.transvection hij c)) :
          GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
        (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
          (1 + c • Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1)) *
          ((u⁻¹ : Matrix.SpecialLinearGroup (Fin (m + 1)) F) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
      rw [MulAut.conj_apply, map_mul, map_mul]
      change (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
          ((Matrix.SpecialLinearGroup.transvection hij c :
            Matrix.SpecialLinearGroup (Fin (m + 1)) F) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
          ((u⁻¹ : Matrix.SpecialLinearGroup (Fin (m + 1)) F) :
            Matrix (Fin (m + 1)) (Fin (m + 1)) F) = _
      rw [gSLr_transvection_coe hij c]
    exact hcoe.trans (hconj c)
  · rw [Subgroup.closure_le]
    rintro g ⟨c, hc⟩
    change g ∈ Subgroup.map Matrix.SpecialLinearGroup.toGL
      (Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj u)) (SpecialLinear.rootSubgroup m F hij))
    rw [Subgroup.mem_map]
    refine ⟨(MulAut.conj u) (Matrix.SpecialLinearGroup.transvection hij c), ?_, ?_⟩
    · change (MulAut.conj u) (Matrix.SpecialLinearGroup.transvection hij c) ∈
        Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj u)) (SpecialLinear.rootSubgroup m F hij)
      rw [Subgroup.mem_map]
      exact ⟨Matrix.SpecialLinearGroup.transvection hij c,
        SpecialLinear.transvection_mem_rootSubgroup hij c, rfl⟩
    · apply Units.ext
      have hcoe : ((Matrix.SpecialLinearGroup.toGL
          ((MulAut.conj u) (Matrix.SpecialLinearGroup.transvection hij c)) :
            GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
          (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
            (1 + c • Matrix.vecMulVec (Pi.single i 1) (Pi.single j 1)) *
            ((u⁻¹ : Matrix.SpecialLinearGroup (Fin (m + 1)) F) :
              Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
        rw [MulAut.conj_apply, map_mul, map_mul]
        change (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
            ((Matrix.SpecialLinearGroup.transvection hij c :
              Matrix.SpecialLinearGroup (Fin (m + 1)) F) :
              Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
            ((u⁻¹ : Matrix.SpecialLinearGroup (Fin (m + 1)) F) :
              Matrix (Fin (m + 1)) (Fin (m + 1)) F) = _
        rw [gSLr_transvection_coe hij c]
      rw [hcoe, hconj c]
      exact hc.symm

end CFSG.StandardType.ClassicalPosition
