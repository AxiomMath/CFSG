module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.BlockDecomp
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.CompCore
import CFSG.Mathlib.Data.Matrix.Mul
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public section

namespace CFSG.StandardType.ClassicalPosition

open CFSG.Assembly

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]

private noncomputable def cpG_blk (T : GL ι F) (ε : Matrix ι ι F) (hε : ε * ε = ε)
    (hT : (T : Matrix ι ι F) * ε = ε * (T : Matrix ι ι F)) : GL ι F :=
  Units.mk ((T : Matrix ι ι F) * ε + (1 - ε)) (((T⁻¹ : GL ι F) : Matrix ι ι F) * ε + (1 - ε))
    (cpG_mul_block _ _ (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) ε hε
      (cpG_inv_commute T ε hT))
    (cpG_mul_block _ _ (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) ε hε hT)

theorem exists_isComponentOf_glBlockCentralizer_GL [Finite F] (S : Set (GL ι F))
    (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s') {J' : Subgroup (GL ι F)}
    (hJ : IsComponentOf J' (Subgroup.centralizer S)) :
    ∃ e, IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e ∧
      IsComponentOf J' ⁅glBlockCentralizer (MonoidHom.id (GL ι F)) S e,
        glBlockCentralizer (MonoidHom.id (GL ι F)) S e⁆ := by
  obtain ⟨e, heprim, hcomp⟩ :=
    Block.exists_isPrimStarIdemIn_isComponentOf_glBlockCentralizer (U := GL ι F) (ι := ι)
      (F := F) (MonoidHom.id (GL ι F)) Function.injective_id S hS id rfl (fun a _ b _ => rfl)
      (fun ε hε hid _ x hx y hy => by
        have hxc : (x : Matrix ι ι F) * ε = ε * (x : Matrix ι ι F) :=
          commute_adjoin (Subgroup.mem_comap.mp hx) hε
        have hyc : (y : Matrix ι ι F) * ε = ε * (y : Matrix ι ι F) :=
          commute_adjoin (Subgroup.mem_comap.mp hy) hε
        let X : GL ι F := cpG_blk x ε hid hxc
        let Y : GL ι F := cpG_blk y ε hid hyc
        refine ⟨Y * X * (X * Y)⁻¹, ?_⟩
        have h : Y * X * (X * Y)⁻¹ * (X * Y) = Y * X := by group
        exact congrArg Units.val h)
      (by rwa [Subgroup.comap_id])
  exact ⟨e, (Block.isPrimStarIdemIn_id_iff _ _).mp heprim, hcomp⟩

end CFSG.StandardType.ClassicalPosition
