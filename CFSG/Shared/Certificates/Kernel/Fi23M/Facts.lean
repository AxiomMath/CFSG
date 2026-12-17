module

public import CFSG.Sporadic.Fi23.SetupBase
import Certificates.Kernel.Fi23M.Checks
import Certificates.Kernel.Fi23M.Facts

namespace CertificateChecks.KernelFi23M
open CFSG.KC.Ord
open CFSG.KC.WP
open CFSG.KD.Fi23M
open CFSG.KS.Mat3
open CertificateChecks.KernelWP
open CFSG.Sporadic.Fi23
set_option maxRecDepth 400000

public theorem matrixFacts : MatrixFacts := by
  refine ⟨A_sq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := rel_one 0 (by norm_num)
    rw [pr0, wordMat_cons, wordMat_cons, wordMat_one, let3] at h
    exact h
  · have h := rel_one 1 (by norm_num)
    rw [pr1, wordMat_rep, ← mat_good 2 (by norm_num), mat_E] at h
    exact h
  · have h := rel_one 2 (by norm_num)
    rw [pr2, wordMat_append, ← mat_good 1 (by norm_num), mat_D] at h
    exact h
  · rw [mA_eq]
    exact ne_one canon_RB1 nA
  · rw [mB_eq]
    exact ne_one canon_RB2 nB
  · rw [← mat_D]
    exact ne_one (good 1 (by norm_num)).1 nD

end CertificateChecks.KernelFi23M
