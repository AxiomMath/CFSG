module

public import Certificates.Kernel.OmegaEight.PlusW
public import Certificates.Kernel.OmegaEight.PlusNodeData
import CFSG.Certificates.Kernel.Common.Harness
public import CFSG.Certificates.Kernel.O8PlusSound
public import CFSG.Certificates.Kernel.O8MaskProved
import CFSG.Shared.Certificates.Kernel.O8PlusSound

public section

namespace CertificateChecks.KernelO8

open CFSG.KC.O8 CFSG.EvenSmallLie.OmegaEight.Stage2 CFSG.EvenSmallLie.OmegaEight.Stage2.PlusW

@[expose] noncomputable def invTP : List ℕ :=
  ((List.range EnTP.m).map (enKey EnTP.D)).filter fun k => k != ID12 && mul12K k k == ID12

theorem invsOf_wP : invsOf wP.tcE.keys = invTP := by
  simp only [invsOf, wP, CFSG.KC.O8.decE_toList_proved, CFSG.KC.O8.mulK_eq_proved, idK_eq, invTP]

theorem invTP_length : invTP.length = 55 := by
  decide +kernel

theorem all_invTP {f : ℕ → Bool} (h : ∀ i < 55, f (invTP.getD i 0) = true) :
    invTP.all f = true := by
  rw [List.all_eq_true]
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
  have := h i (invTP_length ▸ hi)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

set_option maxHeartbeats 0 in
theorem m2_okP : m2Check wP = true := by
  have hb : ∀ v < 4096, (fixMaskW swarK phiK).testBit v = (mulVecK phiK v == v) := fun v hv => by
    rw [CFSG.KC.O8.testBit_fixMaskW_proved _ hv, CFSG.KC.O8.mulVecK_eq_proved]
  rw [m2Check, invsOf_wP, CFSG.KC.O8.allRoots_eqM_proved sw_eq (CFSG.KC.O8.fixMaskW_lt_proved _) hb, ← sw_eq]
  refine all_invTP fun i hi => ?_
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
theorem off_okP : offCheck wP = true := by
  have hr : List.range 4096 = (List.range 4096).filter fun _ => true :=
    (List.filter_eq_self.2 fun _ _ => rfl).symm
  have hb : ∀ v < 4096, (2 ^ 4096 - 1 : ℕ).testBit v = (fun _ => true) v := fun v hv => by
    rw [Nat.testBit_two_pow_sub_one]; simp [hv]
  rw [offCheck, invsOf_wP, hr, CFSG.KC.O8.allRoots_eqM_proved sw_eq (Nat.sub_one_lt (by positivity)) hb]
  refine all_invTP fun i hi => ?_
  interval_cases i <;> decide +kernel

end CertificateChecks.KernelO8
