module

public import CFSG.RankThree.Native.ONSevenArrays
public meta import CFSG.RankThree.Native.ONSevenArrays
public meta import CFSG.Certificates.NativeSchreierCard
public import CFSG.Certificates.NativeSchreierCard
public meta import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.Schreier
import Certificates.Kernel.ONSeven.C8135

public section

namespace CFSG.RankThree.Native

theorem onSeven_trans_check :
    onSevenTransCheck 0 = true ∧ onSevenTransCheck 1 = true ∧ onSevenTransCheck 2 = true ∧
      onSevenTransCheck 3 = true ∧ onSevenTransCheck 4 = true :=
  CertificateChecks.KernelSpor.ONS.facts8135.1

end CFSG.RankThree.Native
