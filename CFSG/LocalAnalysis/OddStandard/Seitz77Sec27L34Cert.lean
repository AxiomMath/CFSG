module

public import CFSG.LocalAnalysis.OddStandard.Seitz77Sec27L34
import Certificates.Kernel.PermCent.K6131Glue
public meta import Certificates.Data.Seitz77Sec27L34Ord3

public section

namespace CFSG.OddStandard.Seitz77

theorem notL34_of_certificate :
    NotL34 :=
  notL34 Certificates.Kernel.PkCV.L34O3.check6131

end CFSG.OddStandard.Seitz77
