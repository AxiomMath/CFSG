module

public import Certificates.Data.Kernel.HS589206E16
import CFSG.Certificates.Kernel.Spor.RawOrbEval

namespace CFSG.KC.HS589206E16
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw.Orb

public theorem ksHB_anyN_spec {n : Nat} {f : Nat → Bool} (h : anyN n f = true) :
    ∃ i < n, f i = true := by
  unfold anyN at h
  by_contra hc
  have hc' : ∀ i < n, (!f i) = true := by
    intro i hi
    cases hfi : f i with
    | false => rfl
    | true => exact absurd ⟨i, hi, hfi⟩ hc
  have hall : allN n (fun i => !f i) = true := allN_iff.2 hc'
  rw [hall] at h
  exact Bool.false_ne_true h

end CFSG.KC.HS589206E16
