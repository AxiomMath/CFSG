module

public import CFSG.LieType.Universal.Unitary.Basic
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
import CFSG.Timmesfeld.LieEmbed.UnitaryIsometry

namespace CFSG.StandardType.ClassicalPosition
open CFSG.LieType.Universal
open CFSG.StandardType
open CFSG.LieType.Universal.Unitary

public theorem gPSUr_unitPairGroup_conj {F : Type} [Field F] {n : ℕ} (σ : F ≃+* F)
    (u : Unitary.SU σ n) (x y : Fin n → F) :
    (unitPairGroup σ.toRingHom (Unitary.antidiag n) x y).map
        (MulAut.conj ((u : GL (Fin n) F)) : MulAut (GL (Fin n) F)).toMonoidHom =
      unitPairGroup σ.toRingHom (Unitary.antidiag n)
        (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) x)
        (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) y) := by
  apply le_antisymm
  · show (unitPairGroup σ.toRingHom (Unitary.antidiag n) x y).map
        (MulAut.conj ((u : GL (Fin n) F)) : MulAut (GL (Fin n) F)).toMonoidHom ≤
      unitPairGroup σ.toRingHom (Unitary.antidiag n)
        (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) x)
        (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) y)
    rw [Subgroup.map_le_iff_le_comap]
    refine Subgroup.closure_le _ |>.mpr ?_
    rintro g ⟨c, hg⟩
    refine Subgroup.mem_comap.mpr (Subgroup.subset_closure ⟨c, ?_⟩)
    change ((MulAut.conj ((u : GL (Fin n) F)) g : GL (Fin n) F) :
      Matrix (Fin n) (Fin n) F) = _
    rw [MulAut.conj_apply]
    simp only [Units.val_mul]
    rw [show ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
        1 + c • Matrix.vecMulVec x
              (Matrix.vecMul (fun i => σ.toRingHom (y i)) (Unitary.antidiag n)) -
          σ.toRingHom c • Matrix.vecMulVec y
              (Matrix.vecMul (fun i => σ.toRingHom (x i)) (Unitary.antidiag n)) from hg]
    exact gPSUr_pairGen_conj σ u x y c
  · refine Subgroup.closure_le _ |>.mpr ?_
    rintro g ⟨c, hg⟩
    refine Subgroup.mem_map.2 ⟨(MulAut.conj (((u : GL (Fin n) F))⁻¹)) g, ?_, ?_⟩
    · refine Subgroup.subset_closure ⟨c, ?_⟩
      show (((MulAut.conj (((u : GL (Fin n) F))⁻¹)) (g : GL (Fin n) F) :
        GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = _
      rw [MulAut.conj_apply]
      simp only [Units.val_mul]
      rw [show ((g : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
          1 + c • Matrix.vecMulVec
                (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) x)
                (Matrix.vecMul (fun i => σ.toRingHom (Matrix.mulVec
                    (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) y i))
                  (Unitary.antidiag n)) -
            σ.toRingHom c • Matrix.vecMulVec
                (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) y)
                (Matrix.vecMul (fun i => σ.toRingHom (Matrix.mulVec
                    (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) x i))
                  (Unitary.antidiag n)) from hg]
      have hux : ((((u : GL (Fin n) F)) : Matrix (Fin n) (Fin n) F))⁻¹ *
          (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) = 1 := by
        have h : ((u : GL (Fin n) F))⁻¹ * (u : GL (Fin n) F) = 1 := inv_mul_cancel _
        simp
      have hx : Matrix.mulVec ((((u : GL (Fin n) F)) : Matrix (Fin n) (Fin n) F))⁻¹
          (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) x) = x := by
        rw [Matrix.mulVec_mulVec, hux, Matrix.one_mulVec]
      have hy : Matrix.mulVec ((((u : GL (Fin n) F)) : Matrix (Fin n) (Fin n) F))⁻¹
          (Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) y) = y := by
        rw [Matrix.mulVec_mulVec, hux, Matrix.one_mulVec]
      simpa [hx, hy, CFSG.Timmesfeld.LieEmbed.uRow] using
        gPSUr_pairGen_conj σ u⁻¹
          (x := Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) x)
          (y := Matrix.mulVec (((u : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)) y) c
    · change ((MulAut.conj ((u : GL (Fin n) F))) *
          (MulAut.conj (((u : GL (Fin n) F))⁻¹))) g = g
      rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

end CFSG.StandardType.ClassicalPosition
