module

public import Certificates.Kernel.OmegaEight.N3MW
public import CFSG.Certificates.Kernel.O8N3Sound
public import Certificates.Kernel.OmegaEight.PnSWEq
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases
public import CFSG.Certificates.Kernel.O8MinusSound
public import CFSG.Certificates.Kernel.O8CentOrbKSound
public import CFSG.Certificates.Kernel.O8PhiImgSound
public import Certificates.Kernel.OmegaEight.CentOrbData
import CFSG.Shared.Certificates.Kernel.O8PlusSound

public section

namespace CertificateChecks.KernelO8

open CFSG.KC.O8 CFSG.EvenSmallLie.OmegaEight CFSG.EvenSmallLie.OmegaEight.Stage2
  CFSG.EvenSmallLie.OmegaEight.N3Split
  CFSG.EvenSmallLie.OmegaEight.N3Split.MinusW

theorem c_okN3M : cCheck wN3M = true := by
  simp only [cCheck, Bool.and_eq_true, beq_iff_eq]
  refine ⟨cE_okN3M, ?_⟩
  simp only [wN3M, decE_keys_size]
  decide +kernel

theorem tc_okN3M : tcCheck wN3M = true := by
  have hsC : sortedK (decE EnN3MC.D EnN3MC.m).keys = true := (Enum.of_enumOK cE_okN3M).2.1
  have hsT : sortedK (decE EnN3MT.D EnN3MT.m).keys = true := (Enum.of_enumOK tcE_okN3M).2.1
  simp only [tcCheck, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨tcE_okN3M, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [wN3M, decE_keys_size]
    decide +kernel
  · simp only [wN3M, gensIn, CFSG.KC.O8.memK_decE_eq_proved hsC (by decide +kernel), ← Array.all_toList,
      N3Split.Minus.tGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl
  · simp only [wN3M, centerCheck, commGens, CFSG.KC.O8.mulK_eq_proved, idK_eq, ← Array.all_toList, CFSG.KC.O8.decE_toList_proved,
      N3Split.Minus.tGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl
  · simp only [commGens, CFSG.KC.O8.mulK_eq_proved, ← Array.all_toList, N3Split.Minus.tGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl
  · simp only [commGens, CFSG.KC.O8.mulK_eq_proved, ← Array.all_toList, N3Split.Minus.tGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl
  · simp only [wN3M, CFSG.KC.O8.memK_decE_eq_proved hsT (by decide +kernel)]
    quickRfl

set_option maxHeartbeats 0 in
theorem uk_okN3M : ukCheck wN3M = true := by
  have hsT : sortedK (decE EnN3MT.D EnN3MT.m).keys = true := (Enum.of_enumOK tcE_okN3M).2.1
  simp only [ukCheck, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨ukE_okN3M, ?_⟩, ?_⟩, ?_⟩
  · simp only [wN3M, decE_keys_size]
    decide +kernel
  · simp only [wN3M, gensIn, CFSG.KC.O8.memK_decE_eq_proved hsT (by decide +kernel), ← Array.all_toList,
      N3Split.Minus.ukGens, N3Split.Minus.tGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl
  · simp only [wN3M, avoidCheck, ← Array.all_toList]
    simp only [candB, CFSG.KC.O8.fixCountF_eqM_proved sw_eq, CFSG.KC.O8.fixVecs_eq_proved, CFSG.KC.O8.commCount_eq_proved, zfixCount, zfixOn,
      CFSG.KC.O8.decE_toList_proved, decE_getD, decE_keys_size, CFSG.KC.O8.mulK_eq_proved, CFSG.KC.O8.mulVecK_eq_proved, idK_eq, List.all_map]
    refine all_range_of_blocks (m := EnN3MUK.m) (s := 3) (nb := 16) (by decide +kernel)
      fun b hb => ?_
    interval_cases b <;> decide +kernel

theorem phi_okN3M : phiCheck wN3M = true := by
  have hi : imgCheckW phiK wN3M.imgX = true := by
    simp only [imgCheckW, CFSG.KC.O8.mulVecK_eq_proved, wN3M]
    quickRfl
  have hinv : invPair phiK phiK = true := by
    simp only [invPair, CFSG.KC.O8.mulK_eq_proved, idK_eq]
    quickRfl
  simp only [phiCheck, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, hi⟩, hinv⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [fixCount_eq_of_imgCheckW hinv hi]
    rfl
  all_goals
    try simp only [commGens, CFSG.KC.O8.mulK_eq_proved, idK_eq, ← Array.all_toList, N3Split.Minus.cGens,
      splitCGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl

theorem p3_okN3M : p3Check wN3M = true := by
  have hs2 : sortedK (decE EnN3MC2.D EnN3MC2.m).keys = true := (Enum.of_enumOK c2E_okN3M).2.1
  simp only [p3Check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨p3E_okN3M, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [wN3M, decE_keys_size]
    decide +kernel
  · simp only [wN3M, gensIn, CFSG.KC.O8.memK_decE_eq_proved hs2 (by decide +kernel), ← Array.all_toList]
    quickRfl
  all_goals
    try simp only [CFSG.KC.O8.mulK_eq_proved, idK_eq]
    decide +kernel

theorem c2_okN3M : c2Check wN3M = true := by
  have hsC : sortedK (decE EnN3MC.D EnN3MC.m).keys = true := (Enum.of_enumOK cE_okN3M).2.1
  have hin : gensIn N3Split.Minus.c2Gens wN3M.cE = true := by
    simp only [wN3M, gensIn, CFSG.KC.O8.memK_decE_eq_proved hsC (by decide +kernel), ← Array.all_toList]
    quickRfl
  have hcb : commGens N3Split.Minus.c2Gens N3Split.Minus.bK = true := by
    simp only [commGens, CFSG.KC.O8.mulK_eq_proved, ← Array.all_toList]
    quickRfl
  have ho : orbCertK wN3M.cE N3Split.Minus.bK orbRsN3M orbCsM = true := by
    simp only [wN3M, orbCertK, CFSG.KC.O8.mulK_eq_proved, CFSG.KC.O8.memK_decE_eq_proved hsC (by decide +kernel)]
    decide +kernel
  have hbb : invPair N3Split.Minus.bK N3Split.Minus.bK = true := by
    simp only [invPair, CFSG.KC.O8.mulK_eq_proved, idK_eq]
    quickRfl
  simp only [c2Check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨c2E_okN3M, ?_⟩, hin⟩, ?_⟩, hcb⟩,
    centInCheck_of_orbCertK cE_okN3M c2E_okN3M ?_ hbb hin hcb ho ?_⟩, ?_⟩
  · simp only [wN3M, decE_keys_size]
    decide +kernel
  · simp only [commGens, CFSG.KC.O8.mulK_eq_proved, ← Array.all_toList]
    quickRfl
  · simp only [wN3M, decE_keys_size]
    decide +kernel
  · simp only [wN3M, decE_keys_size]
    decide +kernel
  · simp only [wN3M, fpowK_eq, idK_eq, ← Array.all_toList, CFSG.KC.O8.decE_toList_proved]
    quickRfl

end CertificateChecks.KernelO8
