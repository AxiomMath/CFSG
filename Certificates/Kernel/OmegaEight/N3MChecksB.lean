module

public import Certificates.Kernel.OmegaEight.N3MW
import CFSG.Certificates.Kernel.Common.Harness

public section

namespace CertificateChecks.KernelO8

open CFSG.KC.O8 CFSG.EvenSmallLie.OmegaEight CFSG.EvenSmallLie.OmegaEight.Stage2
  CFSG.EvenSmallLie.OmegaEight.N3Split
  CFSG.EvenSmallLie.OmegaEight.N3Split.MinusW

theorem bray2_okN3M : brayChk2 wN3M = true := by
  simp only [brayChk2, brayCheck, wN3M, runK_eq, CFSG.KC.O8.mulK_eq_proved, idK_eq, CFSG.KC.O8.contains_decE_eq_proved, gensOK,
    invPair, ← Array.all_toList, N3Split.Minus.base, N3Split.Minus.cGens, N3Split.Minus.tGens,
    splitCGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
  quickRfl

theorem x0_okN3M : N3Split.Minus.x0Chk = true := by
  simp only [N3Split.Minus.x0Chk, runK_eq, CFSG.KC.O8.mulK_eq_proved, idK_eq, gensOK, invPair, ← Array.all_toList,
    N3Split.Minus.base, N3Split.Minus.cGens, N3Split.Minus.tGens, splitCGens, splitTGens,
    CFSG.KC.O8.kronK_eq_proved]
  quickRfl

theorem z_okN3M : N3Split.Minus.zChk = true := by
  simp only [N3Split.Minus.zChk, runK_eq, CFSG.KC.O8.mulK_eq_proved, idK_eq, fpowK_eq, gensOK, invPair,
    ← Array.all_toList, N3Split.Minus.base, N3Split.Minus.cGens, N3Split.Minus.tGens,
    splitCGens, splitTGens, CFSG.KC.O8.kronK_eq_proved]
  quickRfl

end CertificateChecks.KernelO8
