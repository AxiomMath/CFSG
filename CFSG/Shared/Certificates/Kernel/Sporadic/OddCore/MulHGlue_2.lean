module

public import CFSG.Certificates.Kernel.Spor.MulHSound
public import Certificates.Kernel.LocalQT.SV.C4126T
import Certificates.Kernel.LocalQT.SV.C4126TB
import Certificates.Kernel.Sporadic.OddCore.MulHGlue

namespace CFSG.KD.LQT.TB
open CFSG.Sporadic.SmallOddCore
open CFSG.Sporadic.SmallOddCore.Native
open CFSG.Sporadic.Th.Native
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.MulH
open CFSG.KD.LQT.C4126
set_option maxRecDepth 400000

public theorem cent_tab {k : Nat} (hk : k < 43) : hsCentTbl k = tabT (unpack 3850 12 (HC.F k)) := by
  rw [← hsCentTbl_eq hk, tabT_natArr]

end CFSG.KD.LQT.TB
