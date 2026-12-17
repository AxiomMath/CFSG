module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Solomon78.Lemma44SuzL34Check
import Certificates.Kernel.Sporadic.OddCore.Suz10741F

namespace CertificateChecks.KernelSpor.S26990
open CFSG.KS
open CFSG.KS.Raw
open CFSG.EvenSporadicStandard.Solomon78
open CFSG.PSL3Four.Native

public theorem check10741 : suzL34Check = true := by
  have hP : suzL34PtsOK = true := by
    have h := k10741P
    simp only [Bool.and_eq_true] at h
    exact h.1
  have hW := k10741W
  unfold l10741WordTab at hW
  unfold suzL34Check suzL34WordsOK suzL34WordTab suzL34GenTab
  rw [ta_eq, tb_eq, pa_eq, pb_eq, hP, restrOK_of (Or.inl rfl) parts.1,
    restrOK_of (Or.inr rfl) parts.2, hW]
  rfl

end CertificateChecks.KernelSpor.S26990
