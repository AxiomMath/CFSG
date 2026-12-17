module

public import CFSG.Literature.GL52Isos
public meta import CFSG.Literature.GL52Isos
public import CFSG.Literature.GL52LocalCheckInputs
import Certificates.Kernel.Misc.GL52.LC

public section

namespace CFSG.Literature.GL52

open CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Sporadic.Schreier
  CFSG.Sporadic.Schreier.Native

attribute [local instance high] fastGL3

theorem notMem_check :
    (∀ σ : alternatingGroup (Fin 5),
      tblEq 31 (lkTableT tbK1 tbiK1 keyA5 tblA5 σ) (tbl glTau1) = false) ∧
    (∀ M : GL (Fin 3) (ZMod 2),
      tblEq 31 (lkTableT tbK2 tbiK2 keyGL3 tblGL3 M) (tbl glTau2) = false) :=
  CertificateChecks.KernelMisc.GL52L.facts2002.2.2.2.2.1

end CFSG.Literature.GL52
