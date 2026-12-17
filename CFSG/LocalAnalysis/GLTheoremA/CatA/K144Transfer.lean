module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.K144Main
public import CFSG.LocalAnalysis.GLTheoremA.CatA.Y10GField
import CFSG.LocalAnalysis.GLTheoremA.S12.CanonInnBridge
import CFSG.LocalAnalysis.GLTheoremA.S3.ChevTools

public section

namespace CFSG.LocalAnalysis.GLTheoremA.K144

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup glaPComponent_map_fixSubgroup)
open CFSG.LocalAnalysis.GLTheoremA.Y10F
open CFSG.LocalAnalysis.GLTheoremA.Y10GField (InnDiagKind FieldKind)

theorem centerQuot_component {K : Type} [Group K] [Finite K] {α : MulAut K} (hα : α ^ 3 = 1)
    {J : Subgroup K} (hJ : GLAPComponent 3 (fixSubgroup α) J) :
    centerQuotAut K α ^ 3 = 1 ∧
      GLAPComponent 3 (fixSubgroup (centerQuotAut K α))
        (J.map (QuotientGroup.mk' (Subgroup.center K))) ∧
      Nonempty (PSimple 3 J ≃* PSimple 3 (J.map (QuotientGroup.mk' (Subgroup.center K)))) := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hJb : GLAPComponent 3 (fixSubgroup (centerQuotAut K α))
      (J.map (QuotientGroup.mk' (Subgroup.center K))) :=
    glaPComponent_map_fixSubgroup (QuotientGroup.mk' (Subgroup.center K))
      (by rw [QuotientGroup.ker_mk']) α (centerQuotAut K α)
      (fun k => (centerQuotAut_mk K α k).symm) (QuotientGroup.mk'_surjective _) hp hJ
  exact ⟨by rw [← map_pow, hα, map_one], hJb,
    nonempty_pSimple_equiv_map hp (QuotientGroup.mk' (Subgroup.center K)) hJ hJb⟩

end CFSG.LocalAnalysis.GLTheoremA.K144
