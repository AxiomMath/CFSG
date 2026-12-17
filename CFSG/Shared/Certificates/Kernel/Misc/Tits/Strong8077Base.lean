module

public import CFSG.Quasithin.Recognition.CertTitsSimpleInputs
import Certificates.Kernel.Misc.Tits.Strong8077Base

namespace CertificateChecks.TitsStrong8077
open CFSG
open CFSG.Quasithin
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelMisc
open CertificateChecks.KernelMisc.TitsPrim8077
set_option maxRecDepth 400000

public theorem letters₁ : lettersOK 2 (titsAbWords.getD 1 []) = true := by
  rw [words_eq, ← CFSG.KS.Co2SShape.lettersK_eq]
  exact (@split (lettersK 2 (abW.getD 0 [])) (lettersK 2 (abW.getD 1 [])) letters).2

end CertificateChecks.TitsStrong8077

namespace CertificateChecks.TitsStrong8077
open CFSG
open CFSG.Quasithin
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelMisc
open CertificateChecks.KernelMisc.TitsPrim8077
set_option maxRecDepth 400000

public theorem letters₀ : lettersOK 2 (titsAbWords.getD 0 []) = true := by
  rw [words_eq, ← CFSG.KS.Co2SShape.lettersK_eq]
  exact (@split (lettersK 2 (abW.getD 0 [])) (lettersK 2 (abW.getD 1 [])) letters).1

end CertificateChecks.TitsStrong8077
