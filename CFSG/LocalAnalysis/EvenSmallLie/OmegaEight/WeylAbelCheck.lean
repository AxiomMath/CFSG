module

import Certificates.Kernel.LocalComp.Weyl3221
public import CFSG.LocalAnalysis.EvenSmallLie.OmegaEight.WeylAbelData

public section

namespace CFSG.EvenSmallLie.OmegaEight.Weyl

theorem p_list_facts : PListFacts :=
  CertificateChecks.KernelLC.W3221.cert3221.1

theorem pPlus_facts :
    SubListFacts pPlusGens pPlusIdx pPlusMask pPlusWords :=
  CertificateChecks.KernelLC.W3221.cert3221.2.1

theorem q1_facts : SubListFacts q1Gens q1Idx q1Mask q1Words :=
  CertificateChecks.KernelLC.W3221.cert3221.2.2.1

theorem q0_facts : SubListFacts q0Gens q0Idx q0Mask q0Words :=
  CertificateChecks.KernelLC.W3221.cert3221.2.2.2.1

theorem layer_list_facts : LayerFacts :=
  CertificateChecks.KernelLC.W3221.cert3221.2.2.2.2.1

end CFSG.EvenSmallLie.OmegaEight.Weyl
