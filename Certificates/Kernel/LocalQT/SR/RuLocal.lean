module

public import CFSG.Certificates.Kernel.LocalQTSecSound
import Certificates.Kernel.LocalQT.Cmd
import all CFSG.Blueprint.NativeSporadic
meta import Certificates.Data.CFSGNative.SectionRank.RuLocal
public import CFSG.Open.Defs

set_option maxRecDepth 100000

#lqt_sr_cub CFSG.KD.LQT.Ru3 CFSG.SectionRank.Native.ruSylow3Data 2 28
  CFSG.Blueprint.NativeSporadic.RuSeed1 CFSG.Blueprint.NativeSporadic.RuSeed2

#lqt_sr_cub CFSG.KD.LQT.Ru5 CFSG.SectionRank.Native.ruSylow5Data 2 28
  CFSG.Blueprint.NativeSporadic.RuSeed1 CFSG.Blueprint.NativeSporadic.RuSeed2

public section

namespace CertificateChecks.KernelLocalQT

open CFSG.Blueprint CFSG.KC.LQT
open scoped commutatorElement

end CertificateChecks.KernelLocalQT

end
