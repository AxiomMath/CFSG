module

public import CFSG.LocalAnalysis.OddStandard.ONanB2Facts
import Certificates.Kernel.ONanB2.Glue

namespace CertificateChecks.ONanB2
open CFSG.OddStandard.ONanRec.CM
open CFSG.OddStandard.ONanRec.B2K

public theorem b2_facts : B2Facts := b2Facts_of b2_hyp b2_checks

end CertificateChecks.ONanB2
