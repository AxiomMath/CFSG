module

public import CFSG.RankThree.Co2.JConjFacts
import Certificates.Kernel.Co2JRank.Conj

public section

namespace Certificates

open CertificateChecks

end Certificates

end

namespace CertificateChecks.KernelSpor.Co2JRank
open CFSG.RankThree.Co2
set_option maxRecDepth 100000

public theorem w0Facts : W0Facts where
  card := card_W0
  le x hx := by
    obtain ⟨v, hv, rfl⟩ := mem_W0.1 hx
    exact wMat_mem (w0e_vals v hv).2.1
  typeBA_of_mem x hx h1 := by
    obtain ⟨v, hv, rfl⟩ := mem_W0.1 hx
    have h := w0e_vals v hv
    have hne : w0e 4 v ≠ 0 := by
      intro e
      rw [e, wMat_zero] at h1
      exact h1 rfl
    exact (typeBA_iff h.2.1).2 (h.2.2 hne)
  mem_of_typeBA x hx h := by
    obtain ⟨u, hu, rfl⟩ := mem_W.1 hx
    obtain ⟨v, hv, e⟩ := w0e_onto u hu ((typeBA_iff hu).1 h)
    exact mem_W0.2 ⟨v, hv, by rw [e]⟩
  ja := by
    obtain ⟨x, hx, e⟩ := jRankFacts.one
    exact ⟨x, hx, (crConj_iff hx (by norm_num)).2 e⟩

end CertificateChecks.KernelSpor.Co2JRank

namespace CertificateChecks.KernelSpor.Co2JRank
open CFSG.RankThree.Co2
set_option maxRecDepth 100000

public theorem jHypFacts : JHypFacts where
  five := by
    obtain ⟨t₁, h₁, t₂, h₂, t₃, h₃, t₄, h₄, t₅, h₅, c₁, c₂, c₃, c₄, c₅, e⟩ := five
    exact ⟨t₁, h₁, t₂, h₂, t₃, h₃, t₄, h₄, t₅, h₅, (clsA_iff h₁).2 c₁, (clsA_iff h₂).2 c₂,
      (clsA_iff h₃).2 c₃, (clsA_iff h₄).2 c₄, (clsA_iff h₅).2 c₅, e⟩
  three := by
    obtain ⟨u₁, h₁, u₂, h₂, u₃, h₃, c₁, c₂, c₃, e⟩ := three
    exact ⟨u₁, h₁, u₂, h₂, u₃, h₃, (crConj_iff h₁ (by norm_num)).2 c₁,
      (crConj_iff h₂ (by norm_num)).2 c₂, (crConj_iff h₃ (by norm_num)).2 c₃, e⟩

end CertificateChecks.KernelSpor.Co2JRank
