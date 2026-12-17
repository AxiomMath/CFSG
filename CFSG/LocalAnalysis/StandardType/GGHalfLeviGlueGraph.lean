module

public import CFSG.LocalAnalysis.StandardType.GGHalfBlockEmbed
public import CFSG.LocalAnalysis.StandardType.GGHalfKnownGroups
public import CFSG.LocalAnalysis.StandardType.GGTypeAEndNodeAut

public section

namespace CFSG.StandardType.GGHalf

open CFSG.LieType.Universal.SpecialLinear Matrix
open CFSG.ComponentClassification.CatalogueBGraphForm

theorem slGraphAut_slUpper2Hom (m : ℕ) (w : SpecialLinearGroup (Fin (m + 1)) F2) :
    slGraphAut (m + 1 + 1 + 1) F2 (slUpper2Hom m w) =
      slUpper2Hom m (slGraphAut (m + 1) F2 w) := by
  simp only [slUpper2Hom, MonoidHom.comp_apply, slGraphAut_slUpperBlockHom]

theorem slGraphAut_omegaBlock (n : ℕ) (k : Fin n) :
    slGraphAut (n + 1) F2 (omegaBlock n k) = (omegaBlock n k)⁻¹ := by
  let h : k.castSucc ≠ k.succ := (show k.castSucc < k.succ from Fin.castSucc_lt_succ).ne
  have hxy : omegaBlock n k =
      SpecialLinearGroup.transvection h 1 * SpecialLinearGroup.transvection h.symm 1 :=
    omegaBlock_eq_xy n k
  have hx : SpecialLinearGroup.transvection h (1 : F2) *
      SpecialLinearGroup.transvection h 1 = 1 := transvection_self_mul h
  have hy : SpecialLinearGroup.transvection h.symm (1 : F2) *
      SpecialLinearGroup.transvection h.symm 1 = 1 := transvection_self_mul h.symm
  have hγx : slGraphAut (n + 1) F2 (SpecialLinearGroup.transvection h 1) =
      SpecialLinearGroup.transvection h.symm 1 := ggHalfGraphI1_graphAut_transvection h
  have hγy : slGraphAut (n + 1) F2 (SpecialLinearGroup.transvection h.symm 1) =
      SpecialLinearGroup.transvection h 1 := ggHalfGraphI1_graphAut_transvection h.symm
  rw [hxy, map_mul, hγx, hγy, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right hy,
    inv_eq_of_mul_eq_one_right hx]

theorem slGraphAut_mem_halfTorusK {n : ℕ} {t : SpecialLinearGroup (Fin (n + 1)) F2}
    (ht : t ∈ halfTorusK n) : slGraphAut (n + 1) F2 t ∈ halfTorusK n := by
  induction ht using Subgroup.closure_induction with
  | mem t ht =>
    obtain ⟨k, hk, rfl⟩ := ht
    rw [slGraphAut_omegaBlock]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨k, hk, rfl⟩)
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha

end CFSG.StandardType.GGHalf

end
