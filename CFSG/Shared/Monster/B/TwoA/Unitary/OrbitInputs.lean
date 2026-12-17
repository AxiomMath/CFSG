module

public import CFSG.Monster.B.TwoA.Unitary.NData
public import Certificates.Data.Kernel.MonsterB.U6Orb
import CFSG.Certificates.Kernel.Common.Harness
import CFSG.Monster.B.TwoA.Unitary.OrbitInputs

namespace CertificateChecks.Batch3041
open CFSG.Monster.B.TwoA.Unitary
open CFSG.KC.U6Orb
open CFSG.KLie.CT
set_option maxRecDepth 100000

public theorem kRow : shapeL 22 (pw2 22) n6RowArr.toList = true := by quickRfl

end CertificateChecks.Batch3041

namespace CertificateChecks.Batch3041
open CFSG.Monster.B.TwoA.Unitary
open CFSG.KC.U6Orb
open CFSG.KLie.CT
set_option maxRecDepth 100000

public theorem kVec : boundL (pw2 22) n6VecArr.toList = true := by quickRfl

end CertificateChecks.Batch3041
