module

public import CFSG.Certificates.Kernel.TabMatGrpSound
public import CFSG.RankThree.Co2.SylFacts
public import Certificates.Kernel.Co2Syl.Small
import CFSG.Certificates.Kernel.Co2Syl.Words
import Certificates.Kernel.Co2Syl.Letters

namespace CertificateChecks.KernelSpor.Co2J
open CFSG.KC.Co2Syl
open CFSG.KC.TabMatGrp
open CFSG.RankThree.Co2

public theorem MatP_wordK' {w : List ℕ} (hw : ∀ l ∈ w, l < 42) :
    MatP 22 (CertificateChecks.KernelSpor.Co2Syl.wordK w) = wordMat w :=
  MatP_foldR_eq
    (f := CertificateChecks.KernelSpor.Co2Syl.lAt CertificateChecks.KernelSpor.Co2Syl.LT) fun l hl => (rowsMat_eq_MatP (CertificateChecks.KernelSpor.Co2Syl.letters l (hw l hl))).symm

end CertificateChecks.KernelSpor.Co2J
