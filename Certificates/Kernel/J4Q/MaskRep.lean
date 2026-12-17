module

public import Certificates.Kernel.J4Q.QTBase

public section

namespace CertificateChecks.KernelJ4Q

open CFSG.KC.J4Q CFSG.KD.J4Q CFSG.Sporadic.J4.Native

theorem mkId : WfA (idRows ()) ∧ encR (idRows ()) = one := ⟨wf_idRows, enc_idRows hK⟩

theorem mkMul {X Y : Array V2} {x y : Nat} (hX : WfA X ∧ encR X = x) (hY : WfA Y ∧ encR Y = y) :
    WfA (mulRows X Y) ∧ encR (mulRows X Y) = mulJ c rm x y :=
  ⟨wf_mulRows hX.1 hY.1, by rw [enc_mulRows hK hX.1 hY.1, hX.2, hY.2]⟩

theorem mkPow {X : Array V2} {x : Nat} (hX : WfA X ∧ encR X = x) (e : Nat) :
    WfA (powRows X e) ∧ encR (powRows X e) = powJ c rm one x e :=
  ⟨wf_powRows hX.1 e, by rw [enc_powRows hK hX.1, hX.2]⟩

end CertificateChecks.KernelJ4Q

end
