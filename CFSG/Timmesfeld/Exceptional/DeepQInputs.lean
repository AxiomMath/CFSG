module

public import Certificates.Certificate8056
public import CFSG.Certificates.CosetTablePresented

public section

namespace CFSG.Timmesfeld.Moufang.Deep

open CFSG.Certificates CFSG.CosetTable

@[expose] def permA :
    Equiv.Perm (Fin 162) := ⟨ofTab tabA, ofTab tabAi, CertificateChecks.Batch8056.tabA_inv_0.1, CertificateChecks.Batch8056.tabA_inv_0.2⟩

@[expose] def permB :
    Equiv.Perm (Fin 162) := ⟨ofTab tabB, ofTab tabBi, CertificateChecks.Batch8056.tabB_inv_1.1, CertificateChecks.Batch8056.tabB_inv_1.2⟩

@[expose] def permQ :
    Equiv.Perm (Fin 162) := ⟨ofTab tabQ, ofTab tabQi, CertificateChecks.Batch8056.tabQ_inv_2.1, CertificateChecks.Batch8056.tabQ_inv_2.2⟩

@[expose] def psi : Fin 3 → Equiv.Perm (Fin 162) :=
  ![permA, permB, permQ]

@[expose] def w3 (i : Fin 360) : List (Fin 3 × Bool) :=
  (w360.getD i.val []).map fun k => (k.castSucc, true)

abbrev relsAB : List (List (Fin (subsetOf 3 [0, 1]).length × Bool)) :=
  restrictWords (subsetOf 3 [0, 1]) relsQ

end CFSG.Timmesfeld.Moufang.Deep
