module

public import CFSG.CharacterTheory.PSL2Table.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.ProjectiveSemilinear
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace CFSG.GH74.GLS.IVK.L2Borel
open Subgroup
open CFSG.PSL2Table
open CFSG.GorensteinWalter
open scoped MatrixGroups Pointwise
variable {F : Type} [Field F] [Finite F]

omit [Finite F] in
public theorem psl2FieldAut_mk_unip (σ : F ≃+* F) (t : F) :
    psl2FieldAut F σ (mk (unip t)) = mk (unip (σ t)) := by
  have h : Matrix.SpecialLinearGroup.map σ.toRingHom (unip t) = unip (σ t) := by
    apply SL_ext_entries <;> simp [Matrix.SpecialLinearGroup.map_apply_coe]
  rw [psl2FieldAut_apply]
  change psl2RingEquiv σ (QuotientGroup.mk' (Subgroup.center _) (unip t)) =
    QuotientGroup.mk' (Subgroup.center _) (unip (σ t))
  rw [psl2RingEquiv_mk, h]

end CFSG.GH74.GLS.IVK.L2Borel
