module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.BlockDecomp
public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.CompCore
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Data.Matrix.Mul
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public section

namespace CFSG.StandardType.ClassicalPosition

open CFSG.Assembly

private noncomputable def cpL_blk {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F]
    (T : GL ι F) (ε : Matrix ι ι F) (hε : ε * ε = ε)
    (hT : (T : Matrix ι ι F) * ε = ε * (T : Matrix ι ι F)) : GL ι F :=
  Units.mk ((T : Matrix ι ι F) * ε + (1 - ε))
    ((((T⁻¹ : GL ι F)) : Matrix ι ι F) * ε + (1 - ε))
    (cpG_mul_block (T : Matrix ι ι F) (((T⁻¹ : GL ι F)) : Matrix ι ι F)
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
      ε hε (cpG_inv_commute T ε hT))
    (cpG_mul_block (((T⁻¹ : GL ι F)) : Matrix ι ι F) (T : Matrix ι ι F)
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
      ε hε hT)

private lemma cpL_hblock (m : ℕ) (F : Type) [Field F]
    (S : Set (GL (Fin (m + 1)) F))
    (ε : Matrix (Fin (m + 1)) (Fin (m + 1)) F)
    (hε : ε ∈ Algebra.adjoin F (Units.val '' S)) (hid : IsIdempotentElem ε)
    (x y : Matrix.SpecialLinearGroup (Fin (m + 1)) F)
    (hx : x ∈ (Subgroup.centralizer S).comap Matrix.SpecialLinearGroup.toGL)
    (hy : y ∈ (Subgroup.centralizer S).comap Matrix.SpecialLinearGroup.toGL) :
    ∃ w : Matrix.SpecialLinearGroup (Fin (m + 1)) F,
      (Matrix.SpecialLinearGroup.toGL w : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        (((Matrix.SpecialLinearGroup.toGL x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * ε +
            (1 - ε)) *
          ((Matrix.SpecialLinearGroup.toGL y : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * ε +
            (1 - ε))) =
        ((Matrix.SpecialLinearGroup.toGL y : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * ε +
            (1 - ε)) *
          ((Matrix.SpecialLinearGroup.toGL x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * ε +
            (1 - ε)) := by
  have hx' : Matrix.SpecialLinearGroup.toGL x ∈ Subgroup.centralizer S :=
    Subgroup.mem_comap.mp hx
  have hy' : Matrix.SpecialLinearGroup.toGL y ∈ Subgroup.centralizer S :=
    Subgroup.mem_comap.mp hy
  have hxcomm : (Matrix.SpecialLinearGroup.toGL x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
      ε = ε * (Matrix.SpecialLinearGroup.toGL x :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) :=
    commute_adjoin hx' hε
  have hycomm : (Matrix.SpecialLinearGroup.toGL y : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
      ε = ε * (Matrix.SpecialLinearGroup.toGL y :
        Matrix (Fin (m + 1)) (Fin (m + 1)) F) :=
    commute_adjoin hy' hε
  let X : GL (Fin (m + 1)) F :=
    cpL_blk (Matrix.SpecialLinearGroup.toGL x) ε hid hxcomm
  let Y : GL (Fin (m + 1)) F :=
    cpL_blk (Matrix.SpecialLinearGroup.toGL y) ε hid hycomm
  have hXval : (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      (Matrix.SpecialLinearGroup.toGL x : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * ε +
        (1 - ε) := rfl
  have hYval : (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      (Matrix.SpecialLinearGroup.toGL y : Matrix (Fin (m + 1)) (Fin (m + 1)) F) * ε +
        (1 - ε) := rfl
  let c : GL (Fin (m + 1)) F := Y * X * Y⁻¹ * X⁻¹
  have hdet : Matrix.GeneralLinearGroup.det c = 1 := by
    dsimp only [c]
    simpa only [map_mul, map_inv] using
      l3_comm_prod_eq_one (Matrix.GeneralLinearGroup.det Y) (Matrix.GeneralLinearGroup.det X)
  have hdetMat : (c : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply c, hdet, Units.val_one]
  let w : Matrix.SpecialLinearGroup (Fin (m + 1)) F :=
    ⟨(c : Matrix (Fin (m + 1)) (Fin (m + 1)) F), hdetMat⟩
  refine ⟨w, ?_⟩
  have hw : Matrix.SpecialLinearGroup.toGL w = c := by
    apply Units.ext
    rfl
  have hgroup : c * (X * Y) = Y * X := by
    dsimp only [c]
    group
  have hgroup' : (c : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
      ((X : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) =
      (Y : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F) := by
    have h := congrArg (fun u : GL (Fin (m + 1)) F =>
      (u : Matrix (Fin (m + 1)) (Fin (m + 1)) F)) hgroup
    simpa [Units.val_mul] using h
  rw [hw]
  simpa only [hXval, hYval] using hgroup'

theorem exists_isComponentOf_glBlockCentralizer_PSL (m : ℕ) (F : Type) [Field F] [Finite F]
    (S : Set (GL (Fin (m + 1)) F)) (hS : ∀ s ∈ S, ∀ s' ∈ S, Commute s s')
    {J' : Subgroup (Matrix.SpecialLinearGroup (Fin (m + 1)) F)}
    (hJ : IsComponentOf J' ((Subgroup.centralizer S).comap Matrix.SpecialLinearGroup.toGL)) :
    ∃ e, IsPrimIdemIn (Algebra.adjoin F (Units.val '' S)) e ∧
      IsComponentOf J' ⁅glBlockCentralizer Matrix.SpecialLinearGroup.toGL S e,
        glBlockCentralizer Matrix.SpecialLinearGroup.toGL S e⁆ := by
  obtain ⟨e, heprim, hcomp⟩ :=
    Block.exists_isPrimStarIdemIn_isComponentOf_glBlockCentralizer
      (U := Matrix.SpecialLinearGroup (Fin (m + 1)) F)
      (ι := Fin (m + 1)) (F := F)
      (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup (Fin (m + 1)) F →*
          GL (Fin (m + 1)) F)
      Matrix.SpecialLinearGroup.toGL_injective
      S hS id rfl (fun a _ b _ => rfl)
      (fun ε hε hid _ x hx y hy => cpL_hblock m F S ε hε hid x y hx hy)
      hJ
  exact ⟨e, (Block.isPrimStarIdemIn_id_iff _ _).mp heprim, hcomp⟩

end CFSG.StandardType.ClassicalPosition
