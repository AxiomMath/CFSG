module

public import CFSG.LocalAnalysis.StandardType.GGTablePThreeE6TableTDefs
public import CFSG.Blueprint.ChevalleyRootsInputs
public import CFSG.Blueprint.ChevalleyStringsInputs
import CFSG.LocalAnalysis.StandardType.GGTablePThreeE6TableTTransport
import CFSG.LocalAnalysis.StandardType.GGTablePThreeE6TableTStatic
import CFSG.Certificates.Kernel.E6TT.CoverSound
import CFSG.Certificates.Kernel.E6TT.PmSound
import CFSG.Certificates.Kernel.E6TT.TableTA2Sound
import Certificates.Kernel.E6TT.Glue
import Certificates.Kernel.E6TT.CoverCheck
import Certificates.Kernel.E6TT.WeylChecks
import Certificates.Kernel.E6TT.RowChecks
import Certificates.Kernel.E6TT.PmCheck

namespace CertificateChecks.KernelE6TT

open CFSG CFSG.Blueprint.Chevalley CFSG.LieType.AlgebraicGroups CFSG.LieType.Chevalley
open CFSG.KC.E6TT
open Certificates.Data.E6TableT (Vec roots reps classes)
open CFSG.StandardType.TablePThreeKG (E6TableTAt E6TableTStmt repZ e6TableTStmt_iff
  e6TableTAt_genActZ e6TableTAt_repA4A1 e6TableTAt_repD4 e6TableTAt_repA5 e6TableTAt_repD5)

end CertificateChecks.KernelE6TT
