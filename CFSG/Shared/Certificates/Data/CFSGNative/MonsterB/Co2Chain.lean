module

public import Certificates.Data.CFSGNative.MonsterB.Co2Chain

namespace CertificateChecks.KernelSpor.OddCore
open CFSG.Monster.B.Co2.Native

public theorem compA_get {n : Nat} {t u : Array Nat} {i : Nat} (hi : i < n) :
    (compA n t u)[i]! = t[u[i]!]! := by
  rw [getElem!_pos (compA n t u) i (by simp [compA, hi])]
  simp [compA]

end CertificateChecks.KernelSpor.OddCore
