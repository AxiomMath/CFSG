module

public import CFSG.GH74.Filter.Sporadic.Spec
public import CFSG.LocalAnalysis.SectionRank.Sporadic.OpsF3
public import Certificates.Data.CFSGNative.Filter.Fi23Data
public meta import Certificates.Data.CFSGNative.Filter.Fi23Data
import all CFSG.Blueprint.NativeSporadic
public import Certificates.Certificate5028
public import CFSG.Open.Defs

public section

namespace CFSG.GH74.Filter

open CFSG.Blueprint CFSG.SectionRank CFSG.SectionRank.Native

theorem not_gen4_Fi23 : ¬ Gen4 NativeSporadic.Fi23 :=
  (spec3 253).not_gen4_of_secCheck fi23Sec Certificates.certificate5028 (by decide)

end CFSG.GH74.Filter
