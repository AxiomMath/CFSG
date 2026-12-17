module

public import Certificates.Data.Kernel.SporSch.J3F80
public import Certificates.Data.Kernel.SporSch.PairJ3Cert
public import CFSG.Certificates.Kernel.J4Q.Rep
public import CFSG.Certificates.Kernel.Spor.RawDefs
public import CFSG.Sporadic.Schreier.PairJ3FaithfulCheckInputs
import CFSG.Certificates.Kernel.SporSch.J3F80.Words
import CFSG.Certificates.Kernel.SporSch.J3F80.Core
import CFSG.Certificates.Kernel.SporSch.J3F80.Sep

public section

namespace CFSG.KS.SporSch.J3F

open CFSG.KC.Enum CFSG.KC.J4Q CFSG.KS CFSG.KS.SporSch CFSG.KS.Raw CFSG.Monster.B.Co2.Native
open CFSG.Sporadic.Schreier CFSG.Sporadic.Schreier.PairF2 CFSG.Sporadic.Schreier.PairJ3
open CFSG.Sporadic.SmallF2.Native

variable {c rm one pad t0 t1 t2 t3 t4 t5 t6 : Nat}

theorem sep_sound (_hK : Consts c rm one pad t0 t1 t2 t3 t4 t5 t6) {zB RB SI : Nat} {zs : List Nat}
    (hzs : zs.length = 4) (hzB : zB < 2 ^ 3240) (hz : ∀ z ∈ zs, z < 2 ^ 3240)
    (hP : rows80K sepP.toList = true)
    (h : sepK c rm t0 t1 t2 t3 t4 t5 t6 dgK zB RB zs sepTerms sepVec sepIdx (packRowsK sepP.toList)
      sepTree SI = true) :
    sepCheckWith (Array.ofFn fun r : Fin 4 =>
      mulRows 80 (invRowsF2 80 (polarRowsZ 80 zB)) (polarRowsZ 80 (zs.getD r.val 0))) = true := by
  exact SepPf.sep_sound' _hK hzs hzB hz hP h

end CFSG.KS.SporSch.J3F

end
