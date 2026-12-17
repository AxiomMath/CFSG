module

public import CFSG.LocalAnalysis.EvenSporadicStandard.M12Std.YoshQCheck
import Certificates.Kernel.YoshQ.GlueL45
import Certificates.Kernel.YoshQ.GlueModel
import Certificates.Kernel.YoshQ.GlueFacts
import Certificates.Kernel.YoshQ.GlueBound

public section

open CFSG.CosetTable CFSG.EvenSporadicStandard.M12Std.Yosh
open CertificateChecks.KernelYoshQ CFSG.EvenSporadicStandard.M12Std.Yosh

namespace Certificates

open CertificateChecks

theorem certificate450002 : yoshQCheck = true := by
  simp only [yoshQCheck, lemma4Check_true, lemma5Check_true, lemma5ModelCheck_true,
    modelFactsCheck_true, Bool.and_self]

end Certificates
