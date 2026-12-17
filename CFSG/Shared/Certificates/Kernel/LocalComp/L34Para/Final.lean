module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitL34FactsParabolicFacts
import Certificates.Kernel.LocalComp.L34Para.Final

namespace CertificateChecks.KernelLC.L34Para
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.Prim
open CFSG.KS.PEnum
open CFSG.KC.L34K
open CFSG.PSL3Four.Native
open CFSG.ComponentClassification.GrSLit.L34Facts
set_option maxRecDepth 400000

public theorem facts22200 : ParabolicParts where
  okT := rT.2.1
  sizeT := by rw [rT.1, size_pts]
  okB := rB.2.1
  ok₁ := r1.2.1
  size₁ := by rw [r1.1, size_pts]
  ok₂ := r2.2.1
  size₂ := by rw [r2.1, size_pts]
  normal := normal_ok
  inP := inP_ok
  invs := invY.2
  cosets := cosets_ok
  reps := reps_ok

end CertificateChecks.KernelLC.L34Para
