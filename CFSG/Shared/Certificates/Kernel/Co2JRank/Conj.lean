module

public import CFSG.RankThree.Co2.JConjFacts
import Certificates.Kernel.Co2JRank.Conj

namespace CertificateChecks.KernelSpor.Co2JRank
open CFSG.RankThree.Co2
set_option maxRecDepth 100000

public theorem jClassFacts : JClassFacts where
  r_mem := jRankFacts.r_mem
  two := by rw [nJ_eq (by norm_num)]; rfl
  seven := by rw [nJ_eq (by norm_num)]; rfl
  not_nine _ hx := not_nine hx
  span := by
    have hset : {x | x ∈ matGrp jWords ∧ (CrConj (repMat 0) x ∨ CrConj (repMat 7) x)} =
        {x | x ∈ matGrp jWords ∧ (jCls x = 0 ∨ jCls x = 7)} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx, h⟩
        rw [crConj_iff hx (c := 0) (by norm_num), crConj_iff hx (c := 7) (by norm_num)] at h
        exact ⟨hx, h⟩
      · rintro ⟨hx, h⟩
        rw [← crConj_iff hx (c := 0) (by norm_num), ← crConj_iff hx (c := 7) (by norm_num)] at h
        exact ⟨hx, h⟩
    rw [hset]
    exact span

end CertificateChecks.KernelSpor.Co2JRank
