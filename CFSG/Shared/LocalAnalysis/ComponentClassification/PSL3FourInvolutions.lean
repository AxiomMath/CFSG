module

public import CFSG.LocalAnalysis.ComponentClassification.PSL3FourActionData
public import CFSG.LocalAnalysis.ComponentClassification.PSL3FourEnumSpec
public import Certificates.Kernel.LocalComp.L34SChk
import CFSG.Certificates.Kernel.L34KSnd.Tab
import CFSG.LocalAnalysis.ComponentClassification.PSL3FourInvolutions
import Certificates.Kernel.LocalComp.L34Cert

namespace CertificateChecks.KernelLC.L34Gr
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KC.L34K
open CertificateChecks.KernelLC.L34Cert
open CFSG.PSL3Four.Native
open CFSG.ComponentClassification.PSL3Four
set_option maxRecDepth 400000

public theorem S_rep {q : ℕ} (hq : q < 20160) :
    ∃ g ∈ S, TabRep (unpack 42 6 (L34S.T q)) g := by
  refine enumerates_S.sound _ ?_
  have e : (enumBFS 42 gensS 20160).tabs[q]! = unpack 42 6 (L34S.T q) := by
    rw [hS.1]
    exact CFSG.KC.L34KSnd.pts_get hq
  rw [← e]
  exact getElem!_mem (by rw [hS.1, size_pts]; exact hq)

end CertificateChecks.KernelLC.L34Gr
