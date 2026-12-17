module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation
public import CFSG.Foundations.Basic
import CFSG.Mathlib.GroupTheory.IsPerfect

public noncomputable section

namespace CFSG.Quasithin.H13.KG14726

open Subgroup
open scoped commutatorElement

variable {X Y : Type*} [Group X] [Group Y]

@[expose] def quotientCenterCongr (e : X ≃* Y) : X ⧸ center X ≃* Y ⧸ center Y :=
  QuotientGroup.congr (center X) (center Y) e (map_center_eq e)

@[expose] def quotientCenterEquivOfSurjective (hX : CFSG.IsQuasisimple X) (ψ : X →* Y)
    (hψ : Function.Surjective ψ) [Nontrivial Y] : X ⧸ center X ≃* Y ⧸ center Y :=
  have : Group.IsPerfect X := hX.1
  have hker : center X = ((QuotientGroup.mk' (center Y)).comp ψ).ker := by
    rw [← comap_center_eq_center ψ hψ (GH74.GLS.TwoThin.ker_le_center_of_surjective hX ψ hψ)]
    ext x
    simp [MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  (QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ ((QuotientGroup.mk'_surjective _).comp hψ))

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag in
@[expose] def quotientCenterSpecialLinearEquiv (n : ℕ) (F : Type*) [Field F] :
    Matrix.SpecialLinearGroup (Fin n) F ⧸ center (Matrix.SpecialLinearGroup (Fin n) F) ≃*
      projectiveSL n F :=
  QuotientGroup.quotientMulEquivOfEq (scalars_eq_center n F).symm

end CFSG.Quasithin.H13.KG14726

end
