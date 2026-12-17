module

public import CFSG.Sporadic.Recognition.LyonsFinalModular
public import Certificates.Certificate6114
public import Certificates.Certificate6115
public import Certificates.Certificate6116
public import Certificates.Certificate6118
import Certificates.Kernel.Ly6117.Facts
import Certificates.Kernel.LyDce.Facts

public section

namespace CFSG.Sporadic.Recognition.LyonsSims.LyFinal

theorem rb5Bound_holds : RB5Bound :=
  Certificates.certificate6114

theorem rb_mem_modularR :
    ∀ r ∈ RB, r ∈ modularR Rcore107 modularD :=
  Certificates.certificate6116.1

theorem famRel_core107 :
    ∀ r ∈ Rcore107 ++ modularLearned ++ dist2BWords, FamRel eEvCore trEvCore r :=
  Certificates.certificate6116.2

theorem modularD_eq_dist2Relators : modularD = dist2Relators := by decide

theorem kkRel_mem_Rcore107 : kkRel ∈ Rcore107 := by decide

theorem modularR_mem_normalClosure :
    ∀ r ∈ modularR Rcore107 modularD, FreeGroup.mk r ∈ Subgroup.normalClosure
      {x : FreeGroup (Fin 6) |
        x ∈ (Rcore107 ++ modularLearned ++ dist2BWords).map FreeGroup.mk} := by
  intro r hr
  simp only [modularR, List.mem_append] at hr
  rcases hr with (hr | hr) | hr
  · exact Subgroup.subset_normalClosure (List.mem_map_of_mem (by simp [hr]))
  · exact Subgroup.subset_normalClosure (List.mem_map_of_mem (by simp [hr]))
  · rw [modularD_eq_dist2Relators] at hr
    refine Subgroup.normalClosure_mono ?_ (Certificates.certificate6115 r hr)
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    refine List.mem_map_of_mem ?_
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hw
    rcases hw with (rfl | rfl | ⟨e, he, rfl⟩) | hw
    · exact List.mem_append_left _ (List.mem_append_left _ kkRel_mem_Rcore107)
    · exact List.mem_append_left _ (List.mem_append_left _ CertificateChecks.KernelLyDce.trRel_mem)
    · exact List.mem_append_left _ (List.mem_append_left _ (CertificateChecks.KernelLyDce.eRel_mem e he))
    · exact List.mem_append_right _ hw

section Final

theorem s_Ly_leaf :
    CFSG.GH74.GLS.Stage12.S_Ly_leaf :=
  S_Ly_leaf_of_families_modular (R := modularR Rcore107 modularD)
    (Rfam := Rcore107 ++ modularLearned ++ dist2BWords) (eEvs := eEvCore) (trEvs := trEvCore)
    rb_mem_modularR rb5Bound_holds Certificates.certificate6118
    CertificateChecks.KernelLy6117.lyRelCheck_true famRel_core107 modularR_mem_normalClosure

theorem lyRecognition :
    LyRecognition :=
  LyRecognition_of_families_modular (R := modularR Rcore107 modularD)
    (Rfam := Rcore107 ++ modularLearned ++ dist2BWords) (eEvs := eEvCore) (trEvs := trEvCore)
    rb_mem_modularR rb5Bound_holds Certificates.certificate6118
    CertificateChecks.KernelLy6117.lyRelCheck_true famRel_core107 modularR_mem_normalClosure

end Final

end CFSG.Sporadic.Recognition.LyonsSims.LyFinal
