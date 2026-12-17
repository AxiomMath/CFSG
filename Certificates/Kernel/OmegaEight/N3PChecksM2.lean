module

public import Certificates.Kernel.OmegaEight.N3PW
public import Certificates.Kernel.OmegaEight.PlusNodeData
public import CFSG.Certificates.Kernel.O8N3Sound
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases
public import CFSG.Certificates.Kernel.O8MinusSound
import CFSG.Shared.Certificates.Kernel.O8PlusSound

public section

namespace CertificateChecks.KernelO8

open CFSG.KC.O8 CFSG.EvenSmallLie.OmegaEight.Stage2 CFSG.EvenSmallLie.OmegaEight.N3Split
  CFSG.EvenSmallLie.OmegaEight.N3Split.PlusW

@[expose] noncomputable def invN3P : List ℕ :=
  ((List.range EnN3PT.m).map (enKey EnN3PT.D)).filter fun k => k != ID12 && mul12K k k == ID12

theorem invsOf_wN3P : invsOf wN3P.tcE.keys = invN3P := by
  simp only [invsOf, wN3P, CFSG.KC.O8.decE_toList_proved, CFSG.KC.O8.mulK_eq_proved, idK_eq, invN3P]

theorem invN3P_length : invN3P.length = 87 := by decide +kernel

set_option maxHeartbeats 0 in
theorem m2_okN3P : m2Check wN3P = true := by
  have hb : ∀ v < 4096, (fixMaskW swarK phiK).testBit v = (mulVecK phiK v == v) := fun v hv => by
    rw [CFSG.KC.O8.testBit_fixMaskW_proved _ hv, CFSG.KC.O8.mulVecK_eq_proved]
  rw [m2Check, allRootsMinF_eq (base := (List.range 4096).filter fun v => mulVecK phiK v == v)
      (fun v hv => List.mem_range.1 (List.mem_filter.1 hv).1), invsOf_wN3P, allRootsMin]
  simp only [commAbove, CFSG.KC.O8.mulK_eq_proved, rootCheck_eqM_proved sw_eq hb]
  rw [← sw_eq]
  refine all_of_getD invN3P_length fun i hi => ?_
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
theorem off_okN3P : offCheck wN3P = true := by
  have hr : List.range 4096 = (List.range 4096).filter fun _ => true :=
    (List.filter_eq_self.2 fun _ _ => rfl).symm
  have hb : ∀ v < 4096, (2 ^ 4096 - 1 : ℕ).testBit v = (fun _ => true) v := fun v hv => by
    rw [Nat.testBit_two_pow_sub_one]; simp [hv]
  rw [offCheck, allRootsMinF_eq (base := List.range 4096) (fun v hv => List.mem_range.1 hv),
    invsOf_wN3P, allRootsMin, hr]
  simp only [commAbove, CFSG.KC.O8.mulK_eq_proved, rootCheck_eqM_proved sw_eq hb]
  refine all_of_getD invN3P_length fun i hi => ?_
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
theorem no_okN3P : noChk wN3P = true := by
  simp only [noChk, wN3P, ← Array.all_toList, CFSG.KC.O8.decE_toList_proved, List.all_map, fpowK_eq, idK_eq]
  refine all_range_of_blocks (s := 12) (nb := 20) (by decide +kernel) fun b hb => ?_
  interval_cases b <;> decide +kernel

end CertificateChecks.KernelO8
