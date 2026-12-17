module

import Certificates.Kernel.KDenseP.TwoPoint.Th
public import CFSG.Monster.Existence.TwoPoint.ThCheck
public import CFSG.Monster.Existence.TwoPoint.ThreeRepsDefs

public section

namespace CFSG.Monster.Existence

open CFSG.Monster.AxisCount

theorem thConjOrdCheck_ok :
    wordLin (thRhoT ++ thCAlpha) = wordLin (thCAlpha ++ thWAlpha) ∧
      wordLin (thRhoT ++ thCBeta) = wordLin (thCBeta ++ thWBeta) :=
  CertificateChecks.KernelKDenseP.TwoPoint.c6082.1

theorem thThreeCCheck_ok :
    wordLin (wordThreeC ++ thWG) = wordLin (thWG ++ thWAB) :=
  CertificateChecks.KernelKDenseP.TwoPoint.c6082.2

end CFSG.Monster.Existence
