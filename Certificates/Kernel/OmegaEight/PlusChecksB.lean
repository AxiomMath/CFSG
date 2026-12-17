module

public import Certificates.Kernel.OmegaEight.PlusW
public import CFSG.Certificates.Kernel.O8PlusSound
public import CFSG.Certificates.Kernel.O8CentOrbKSound
public import Certificates.Kernel.OmegaEight.CentOrbData
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CertificateChecks.KernelO8

open CFSG.KC.O8 CFSG.EvenSmallLie.OmegaEight.Stage2 CFSG.EvenSmallLie.OmegaEight.Stage2.PlusW

theorem c2_okP : c2Check wP = true := by
  have hsC : sortedK (decE EnCP.D EnCP.m).keys = true := (Enum.of_enumOK cE_ok).2.1
  have hin : gensIn Plus.c2Gens wP.cE = true := by
    simp only [wP, gensIn, CFSG.KC.O8.memK_decE_eq_proved hsC (by decide +kernel), ← Array.all_toList]
    quickRfl
  have hcb : commGens Plus.c2Gens Plus.bK = true := by
    simp only [commGens, CFSG.KC.O8.mulK_eq_proved, ← Array.all_toList]
    quickRfl
  have ho : orbCertK wP.cE Plus.bK orbRsP orbCsN3P = true := by
    simp only [wP, orbCertK, CFSG.KC.O8.mulK_eq_proved, CFSG.KC.O8.memK_decE_eq_proved hsC (by decide +kernel)]
    decide +kernel
  have hbb : invPair Plus.bK Plus.bK = true := by
    simp only [invPair, CFSG.KC.O8.mulK_eq_proved, idK_eq]
    quickRfl
  simp only [c2Check, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨c2E_ok, ?_⟩, hin⟩, ?_⟩, hcb⟩,
    centInCheck_of_orbCertK cE_ok c2E_ok ?_ hbb hin hcb ho ?_⟩
  · simp only [wP, decE_keys_size]
    decide +kernel
  · simp only [commGens, CFSG.KC.O8.mulK_eq_proved, ← Array.all_toList]
    quickRfl
  · simp only [wP, decE_keys_size]
    decide +kernel
  · simp only [wP, decE_keys_size]
    decide +kernel

theorem bray0_okP : brayChk wP 0 Plus.brayProg0 Plus.brayOut0 = true := by
  simp only [brayChk, brayCheck, wP, runK_eq, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.contains_decE_eq_proved, gensOK,
    invPair, ← Array.all_toList]
  quickRfl

theorem bray1_okP : brayChk wP 1 Plus.brayProg1 Plus.brayOut1 = true := by
  simp only [brayChk, brayCheck, wP, runK_eq, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.contains_decE_eq_proved, gensOK,
    invPair, ← Array.all_toList]
  quickRfl

theorem bray2_okP : brayChk wP 2 Plus.brayProg2 Plus.brayOut2 = true := by
  simp only [brayChk, brayCheck, wP, runK_eq, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.contains_decE_eq_proved, gensOK,
    invPair, ← Array.all_toList]
  quickRfl

theorem bray3_okP : brayChk wP 3 Plus.brayProg3 Plus.brayOut3 = true := by
  simp only [brayChk, brayCheck, wP, runK_eq, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.contains_decE_eq_proved, gensOK,
    invPair, ← Array.all_toList]
  quickRfl

theorem bray6_okP : brayChk wP 6 Plus.brayProg6 Plus.brayOut6 = true := by
  simp only [brayChk, brayCheck, wP, runK_eq, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.contains_decE_eq_proved, gensOK,
    invPair, ← Array.all_toList]
  quickRfl

theorem bray7_okP : brayChk wP 7 Plus.brayProg7 Plus.brayOut7 = true := by
  simp only [brayChk, brayCheck, wP, runK_eq, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.contains_decE_eq_proved, gensOK,
    invPair, ← Array.all_toList]
  quickRfl

end CertificateChecks.KernelO8
