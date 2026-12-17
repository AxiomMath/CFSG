module

public import Certificates.Kernel.OmegaEight.N3PW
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
  CFSG.EvenSmallLie.OmegaEight.N3Split.PlusW

theorem c_okN3P : cCheck wN3P = true := by
  simp only [cCheck, Bool.and_eq_true, beq_iff_eq]
  refine ⟨cE_okN3P, ?_⟩
  simp only [wN3P, decE_keys_size]
  decide +kernel

theorem tc_okN3P : tcCheck wN3P = true := by
  have hsC : sortedK (decE EnN3PC.D EnN3PC.m).keys = true := (Enum.of_enumOK cE_okN3P).2.1
  have hsT : sortedK (decE EnN3PT.D EnN3PT.m).keys = true := (Enum.of_enumOK tcE_okN3P).2.1
  simp only [tcCheck, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨tcE_okN3P, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [wN3P, decE_keys_size]
    decide +kernel
  · simp only [wN3P, gensIn, CFSG.KC.O8.memK_decE_eq_proved hsC (by decide +kernel), ← Array.all_toList,
      N3Split.Plus.tGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl
  · simp only [wN3P, centerCheck, commGens, CFSG.KC.O8.mulK_eq_proved, idK_eq, ← Array.all_toList, CFSG.KC.O8.decE_toList_proved,
      N3Split.Plus.tGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl
  · simp only [commGens, CFSG.KC.O8.mulK_eq_proved, ← Array.all_toList, N3Split.Plus.tGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl
  · simp only [commGens, CFSG.KC.O8.mulK_eq_proved, ← Array.all_toList, N3Split.Plus.tGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl
  · simp only [wN3P, CFSG.KC.O8.memK_decE_eq_proved hsT (by decide +kernel)]
    quickRfl

set_option maxHeartbeats 0 in
theorem uk_okN3P : ukCheck wN3P = true := by
  have hsT : sortedK (decE EnN3PT.D EnN3PT.m).keys = true := (Enum.of_enumOK tcE_okN3P).2.1
  simp only [ukCheck, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨ukE_okN3P, ?_⟩, ?_⟩, ?_⟩
  · simp only [wN3P, decE_keys_size]
    decide +kernel
  · simp only [wN3P, gensIn, CFSG.KC.O8.memK_decE_eq_proved hsT (by decide +kernel), ← Array.all_toList,
      N3Split.Plus.ukGens, N3Split.Plus.tGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl
  · simp only [wN3P, avoidCheck, ← Array.all_toList]
    simp only [candB, CFSG.KC.O8.fixCountF_eqM_proved sw_eq, CFSG.KC.O8.fixVecs_eq_proved, CFSG.KC.O8.commCount_eq_proved, zfixCount, zfixOn,
      CFSG.KC.O8.decE_toList_proved, decE_getD, decE_keys_size, CFSG.KC.O8.mulK_eq_proved, CFSG.KC.O8.mulVecK_eq_proved, idK_eq, List.all_map]
    refine all_range_of_blocks (m := EnN3PUK.m) (s := 3) (nb := 16) (by decide +kernel)
      fun b hb => ?_
    interval_cases b <;> decide +kernel

theorem phi_okN3P : phiCheck wN3P = true := by
  have hi : imgCheckW phiK wN3P.imgX = true := by
    simp only [imgCheckW, CFSG.KC.O8.mulVecK_eq_proved, wN3P]
    quickRfl
  have hinv : invPair phiK phiK = true := by
    simp only [invPair, CFSG.KC.O8.mulK_eq_proved, idK_eq]
    quickRfl
  simp only [phiCheck, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, hi⟩, hinv⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [fixCount_eq_of_imgCheckW hinv hi]
    rfl
  all_goals
    try simp only [commGens, CFSG.KC.O8.mulK_eq_proved, idK_eq, ← Array.all_toList, N3Split.Plus.cGens,
      splitCGens, CFSG.KC.O8.kronK_eq_proved]
    quickRfl

theorem p3_okN3P : p3Check wN3P = true := by
  have hs2 : sortedK (decE EnN3PC2.D EnN3PC2.m).keys = true := (Enum.of_enumOK c2E_okN3P).2.1
  simp only [p3Check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨p3E_okN3P, ?_⟩, ?_⟩
  · simp only [wN3P, decE_keys_size]
    decide +kernel
  · simp only [wN3P, gensIn, CFSG.KC.O8.memK_decE_eq_proved hs2 (by decide +kernel), ← Array.all_toList]
    quickRfl

theorem c2_okN3P : c2Check wN3P = true := by
  have hsC : sortedK (decE EnN3PC.D EnN3PC.m).keys = true := (Enum.of_enumOK cE_okN3P).2.1
  have hin : gensIn N3Split.Plus.c2Gens wN3P.cE = true := by
    simp only [wN3P, gensIn, CFSG.KC.O8.memK_decE_eq_proved hsC (by decide +kernel), ← Array.all_toList]
    quickRfl
  have hcb : commGens N3Split.Plus.c2Gens N3Split.Plus.bK = true := by
    simp only [commGens, CFSG.KC.O8.mulK_eq_proved, ← Array.all_toList]
    quickRfl
  have ho : orbCertK wN3P.cE N3Split.Plus.bK orbRsN3P orbCsN3P = true := by
    simp only [wN3P, orbCertK, CFSG.KC.O8.mulK_eq_proved, CFSG.KC.O8.memK_decE_eq_proved hsC (by decide +kernel)]
    decide +kernel
  have hbb : invPair N3Split.Plus.bK N3Split.Plus.bK = true := by
    simp only [invPair, CFSG.KC.O8.mulK_eq_proved, idK_eq]
    quickRfl
  simp only [c2Check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨c2E_okN3P, ?_⟩, hin⟩, ?_⟩, hcb⟩,
    centInCheck_of_orbCertK cE_okN3P c2E_okN3P ?_ hbb hin hcb ho ?_⟩, ?_⟩
  · simp only [wN3P, decE_keys_size]
    decide +kernel
  · simp only [commGens, CFSG.KC.O8.mulK_eq_proved, ← Array.all_toList]
    quickRfl
  · simp only [wN3P, decE_keys_size]
    decide +kernel
  · simp only [wN3P, decE_keys_size]
    decide +kernel
  · simp only [wN3P, fpowK_eq, idK_eq, ← Array.all_toList, CFSG.KC.O8.decE_toList_proved]
    quickRfl

end CertificateChecks.KernelO8
