
module

public import CFSG.GF2Type.Smith1979.IdxFourModelTrvBase

import Certificates.Kernel.IdxFour.X0Cent

public section

namespace CFSG.GF2Type.Smith1979.IdxFour

open CFSG.GF2Type.Smith1979.GammaU CFSG.GF2Type.Smith1979.GammaU.StepA
open CFSG.GF2Type.Smith1979.GammaU.Viol

theorem card_centralizer_x0 :
    Nat.card ↥(M0 ⊓ Subgroup.centralizer {x0}) = 311040 :=
  KD.IF4X.card_centralizer_s12e

end CFSG.GF2Type.Smith1979.IdxFour
