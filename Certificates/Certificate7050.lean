
module

public import Certificates.Certificate7050Base
import all Certificates.Certificate7050Base

public import CFSG.Quasithin.Recognition.RuRank3TitsClsInputs
public import CFSG.Quasithin.Recognition.RuRank3Tits13Base
import CFSG.Sporadic.Schreier.TitsCertCheckInputs
import Certificates.Kernel.EvenBN.CNtEq
import Certificates.Kernel.Misc.Tits.Cls7050S0
import Certificates.Kernel.Misc.Tits.Cls7050S1
import Certificates.Kernel.Misc.Tits.Cls7050S2
import Certificates.Kernel.Misc.Tits.Cls7050S3
import Certificates.Kernel.Misc.Tits.Cls7050S4
import Certificates.Kernel.Misc.Tits.Cls7050S5
import Certificates.Kernel.Misc.Tits.Cls7050S6
import Certificates.Kernel.Misc.Tits.Cls7050S7
import Certificates.Kernel.Misc.Tits.Cls7050S8
import Certificates.Kernel.Misc.Tits.Cls7050S9
import Certificates.Kernel.Misc.Tits.Cls7050S10
import Certificates.Kernel.Misc.Tits.Cls7050S11
import Mathlib.Tactic.IntervalCases
import Certificates.Kernel.Misc.Tits.Bad7050
import Certificates.Kernel.Misc.Tits.K0Use7050
import Certificates.Kernel.Sporadic.Tits.Order2264
import Certificates.Kernel.Misc.Tits.Pi7092
import CFSG.Certificates.Kernel.Spor.PackFld
import CFSG.Certificates.Kernel.Spor.RawOrbEval
import CFSG.Certificates.Kernel.Spor.RawSiftKConv
import CFSG.Certificates.Kernel.Spor.SiftRSound
import CFSG.Certificates.Kernel.Spor.RawSound
import CFSG.Certificates.Kernel.Spor.PackWord
import CFSG.Certificates.Kernel.Spor.PrimSound
import CFSG.Certificates.Kernel.BfsPinAlg
import CFSG.Sporadic.Schreier.TitsCert
import CFSG.Sporadic.Schreier.TitsChain

public section

set_option maxRecDepth 400000

open CFSG CFSG.Quasithin CFSG.Quasithin.RuRank3 CFSG.Sporadic.Schreier.Tits CFSG.Sporadic.RuSchreier
open CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.Certificates CFSG.Certificates.Native
open scoped MatrixGroups
open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim
open CertificateChecks.KernelMisc CertificateChecks.KernelMisc.Tits7050
open CertificateChecks.KernelSpor.Tits2264 CertificateChecks.KernelSporSch
open CFSG.KS.Raw.Orb (bIf_eq)

namespace Certificates

open CertificateChecks

end Certificates

end
