module

public import Certificates.Kernel.OmegaEight.N3MW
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
  CFSG.EvenSmallLie.OmegaEight.N3Split CFSG.EvenSmallLie.OmegaEight.N3Split.MinusW

set_option maxHeartbeats 0 in
theorem nc_okN3M : ncChk wN3M = true := by
  have hsC : sortedK (decE EnN3MC.D EnN3MC.m).keys = true := (Enum.of_enumOK cE_okN3M).2.1
  have hmC : EnN3MC.m < 2 ^ 17 := by decide +kernel
  simp only [ncChk, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [wN3M, decE_getD, decE_keys_size, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.fixCountF_eqM_proved sw_eq]
    refine all_range_of_blocks (m := EnN3MC.m) (s := 12) (nb := 26) (by decide +kernel)
      fun b hb => ?_
    interval_cases b <;> decide +kernel
  · simp only [wN3M, invPair, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.memK_decE_eq_proved hsC hmC, CFSG.KC.O8.fixCountF_eqM_proved sw_eq]
    quickRfl
  · simp only [wN3M]
    rw [chainAux_eq _ _ (CFSG.KC.O8.memK_decE_eq_proved hsC hmC)]
    quickRfl
  · apply linCheckWith_of_P
    simp only [wN3M, commCons]
    quickRfl
  · simp only [wN3M, idK_eq]
    quickRfl
  · simp only [CFSG.KC.O8.mulK_eq_proved, idK_eq]
    decide +kernel
  · simp only [wN3M, CFSG.KC.O8.memK_decE_eq_proved hsC hmC]
    quickRfl

end CertificateChecks.KernelO8
