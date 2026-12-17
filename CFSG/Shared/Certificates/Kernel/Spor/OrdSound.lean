module

public import CFSG.Certificates.Kernel.Spor.OrdSound
public import Certificates.Data.Kernel.LocalQT.Sec

namespace CFSG.KC.LQT.SecS
open CFSG.KS.Ord
open scoped Matrix

public theorem mul_sound (c : Lay) (hc : c.ok = true) {A B : Nat} (hA : Canon c.p c.d c.w A)
    (hB : Canon c.p c.d c.w B) :
    Canon c.p c.d c.w (c.mul A B) ∧
      ordMat c.p c.d c.w c.S (c.mul A B) = ordMat c.p c.d c.w c.S A * ordMat c.p c.d c.w c.S B :=
  mulR_sound hc hA hB

end CFSG.KC.LQT.SecS
