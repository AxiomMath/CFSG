module

public import Certificates.Kernel.SporSch.PairBT.McLSylChk
public import Certificates.Kernel.SporSch.PairBT.McLSylZ1
public import Certificates.Kernel.SporSch.PairBT.McLSylZ2
public import CFSG.Sporadic.Schreier.PairMcLCheck
public import Certificates.Data.CFSGNative.PairSchreier.Counts
public meta import CFSG.Sporadic.Schreier.PairMcLCheck
public meta import Certificates.Data.CFSGNative.PairSchreier.Core
public meta import Certificates.Data.CFSGNative.PairSchreier.Counts
public import CFSG.Sporadic.Schreier.PairMcLTotal2Inputs
public import CFSG.Certificates.Kernel.Spor.Loops
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelSporSch.McLSylFacts

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Prim CFSG.KS.M11 CFSG.KS.SporSch CFSG.KS.SporSch.MOC
open CFSG.KS.SporSch.MBT CFSG.Sporadic.Schreier CFSG.Sporadic.Schreier.PairNative
open CFSG.Sporadic.Schreier.PairMcL CertificateChecks.KernelSporSch
open CertificateChecks.KernelSporSch.McLSylChk

theorem rows1 : Nat.beq (11 * ((List.range 8).map McLSylZ1.C0).sum +
    11 * ((List.range 8).map McLSylZ1.C1).sum) 594 = true := by quickRfl

theorem rows2 : Nat.beq (11 * ((List.range 8).map McLSylZ2.C0).sum +
    11 * ((List.range 8).map McLSylZ2.C1).sum) 22 = true := by quickRfl

theorem o12 : ordWK 275 9 bs [PMcL.S 1, PMcL.S 1, PMcL.S 0] 12 = true := by quickRfl
theorem o14 : ordWK 275 9 bs [PMcL.S 1, PMcL.S 1, PMcL.S 0, PMcL.S 1, PMcL.S 0] 14 = true := by
  quickRfl
theorem o10 : ordWK 275 9 bs [PMcL.S 1, PMcL.S 1, PMcL.S 1, PMcL.S 0, PMcL.S 1, PMcL.S 1,
    PMcL.S 0, PMcL.S 1, PMcL.S 0] 10 = true := by quickRfl

end CertificateChecks.KernelSporSch.McLSylFacts

end
