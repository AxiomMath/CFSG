module

public import Certificates.Kernel.OmegaEight.N3PW
public import Certificates.Kernel.OmegaEight.PnSWEq
public import CFSG.Certificates.Kernel.O8N3Sound
import CFSG.Certificates.Kernel.Common.Harness
import CFSG.Certificates.Kernel.O8UnitSound
import Mathlib.Tactic.IntervalCases
public import CFSG.Certificates.Kernel.O8MinusSound
import CFSG.Shared.Certificates.Kernel.O8PlusSound

public section

namespace CertificateChecks.KernelO8

open CFSG.KC.O8 CFSG.EvenSmallLie.OmegaEight CFSG.EvenSmallLie.OmegaEight.Stage2
  CFSG.EvenSmallLie.OmegaEight.N3Split CFSG.EvenSmallLie.OmegaEight.N3Split.PlusW

set_option maxHeartbeats 0 in
theorem nc_okN3P : ncChk wN3P = true := by
  have hsC : sortedK (decE EnN3PC.D EnN3PC.m).keys = true := (Enum.of_enumOK cE_okN3P).2.1
  have hmC : EnN3PC.m < 2 ^ 17 := by decide +kernel
  simp only [ncChk, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [wN3P, decE_getD, decE_keys_size, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.fixCountF_eqM_proved sw_eq]
    refine all_range_of_blocks (m := EnN3PC.m) (s := 12) (nb := 20) (by decide +kernel)
      fun b hb => ?_
    interval_cases b <;> decide +kernel
  · simp only [wN3P, invPair, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.memK_decE_eq_proved hsC hmC, CFSG.KC.O8.fixCountF_eqM_proved sw_eq]
    quickRfl
  · simp only [wN3P]
    rw [chainAux_eq _ _ (CFSG.KC.O8.memK_decE_eq_proved hsC hmC)]
    quickRfl
  · apply linCheckWith_of_P
    simp only [wN3P, commCons]
    quickRfl
  · simp only [wN3P, idK_eq]
    quickRfl
  · simp only [CFSG.KC.O8.mulK_eq_proved, idK_eq]
    decide +kernel
  · simp only [wN3P, CFSG.KC.O8.memK_decE_eq_proved hsC hmC]
    quickRfl

end CertificateChecks.KernelO8
