module

public import CFSG.Quasithin.Recognition.CertU33PresInputs
public import CFSG.Certificates.Kernel.Misc.Coset.PG
public import CFSG.Certificates.CosetTableColumns
public import Certificates.Kernel.Misc.Coset.XU33a
public import Certificates.Kernel.Misc.Coset.XU33b

public section

namespace CertificateChecks.KernelMiscCoset.C8081

open CFSG.CosetTable CFSG.KC.MiscCoset CFSG.Quasithin

theorem relsA_eq : u33PresRels.map encW = CFSG.KBRoute.XU33a.rels := by decide +kernel

theorem relsB_eq : u33PresRelsA.map encW = CFSG.KBRoute.XU33b.rels := by decide +kernel

theorem wordsA_eq : CFSG.KBRoute.XU33a.T1.words =
    (subsetOf 5 [0, 1, 2, 3]).map fun x => [(x.val, true)] := by decide +kernel

end CertificateChecks.KernelMiscCoset.C8081

end
