module

public import Certificates.Kernel.HeLoc.SevenOrd4
public import Certificates.Kernel.HeLoc.SevenBase
public import CFSG.HardMathSupport.Dickson.I271.SporGenAux.OrderFour
public import CFSG.Certificates.Kernel.Misc.ArrEnumOps
public import CFSG.Certificates.Kernel.Misc.ArrEnumSound
import CFSG.Init.Data.Array.Basic

public section

set_option maxRecDepth 400000

namespace CertificateChecks.KernelHeLoc.Seven

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KC.Misc.ArrEnum CFSG.Monster.B.Co2.Native
open CFSG.RankThree.PartOne

theorem permB67 : permB 8330 14 (A 67) = true :=
  permB_of_pp (pp_of_permOK dihSz (perm_k 67 (by norm_num)))

theorem orderFour : CFSG.HardMathSupport.Dickson.I271.orderFourOK 8330 heSevenC1Gens[2]! = true := by
  have e : heSevenC1Gens[2]! = unpack 8330 14 (A 67) := by
    rw [heSevenC1Gens]
    exact (CFSG.lit3_2 _ _ _).trans (arr_eq 67 (by norm_num))
  have hid : permB 8330 14 (pidn 8330 14) = true :=
    permB_of_pp (CFSG.KC.BfsPin.PP.id dihSz)
  rw [e, CFSG.HardMathSupport.Dickson.I271.orderFourOK, CFSG.KC.BfsPin.validA_unpack permB67,
    pow_unpack dihSz permB67, pow_unpack dihSz permB67, CFSG.KC.BfsPin.idA_eq dihSz,
    CFSG.KC.Misc.ArrEnum.eqA_unpack' dihSz (permB_ppow dihSz permB67 4) hid,
    CFSG.KC.Misc.ArrEnum.eqA_unpack' dihSz (permB_ppow dihSz permB67 2) hid, ord4, ord2]
  rfl

end CertificateChecks.KernelHeLoc.Seven

end
