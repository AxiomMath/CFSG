module

public import CFSG.Sporadic.SmallOddCore.McLData
public import CFSG.Sporadic.SmallOddCore.ClassSimple
public import CFSG.Sporadic.SuzOddCore.RestrictDefs
public meta import CFSG.Sporadic.SmallOddCore.McLData
public meta import CFSG.Sporadic.SmallOddCore.ClassSimple
public meta import CFSG.Sporadic.SuzOddCore.RestrictDefs
public meta import Certificates.Data.CFSGNative.PSL3Four.Basic
public import CFSG.Sporadic.SmallOddCore.McLLocalCheckInputs
public import CFSG.Sporadic.SmallOddCore.SylowSimple
import Certificates.Kernel.Sporadic.OddCore.McLLF

public section

namespace CFSG.Sporadic.SmallOddCore

open CFSG.PSL3Four.Native CFSG.Sporadic.SuzOddCore CFSG.Sporadic.SmallOddCore.Native
open CFSG.Sporadic.Th.Native

theorem mclX_basic :
    mclFix.length = 35 ∧ mclXGens.size = 2 ∧ invsOK 35 mclXGens mclXInvs = true ∧
      mclXOrbits.size = 14 ∧ permOK 275 (mclCentTbl 4) = true ∧
      ∀ k < 2, permOK 275 (mclCentTbl (k + 5)) = true :=
  CertificateChecks.KernelSpor.McL2287.facts2287.1

theorem mclX_enum : enumOK 35 mclXGens mclXEnum = true ∧ mclXEnum.tabs.size = 20160 :=
  CertificateChecks.KernelSpor.McL2287.facts2287.2.1

end CFSG.Sporadic.SmallOddCore
