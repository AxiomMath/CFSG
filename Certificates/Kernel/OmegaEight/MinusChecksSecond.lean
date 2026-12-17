module

public import Certificates.Kernel.OmegaEight.MinusW
public import Certificates.Kernel.OmegaEight.PlusNodeData
public import CFSG.Certificates.Kernel.O8MinusSound
import CFSG.Certificates.Kernel.Common.Harness
import Mathlib.Tactic.IntervalCases
public import CFSG.Certificates.Kernel.O8MaskProved
import CFSG.Shared.Certificates.Kernel.O8PlusSound

public section

namespace CertificateChecks.KernelO8

open CFSG.KC.O8 CFSG.EvenSmallLie.OmegaEight.Stage2 CFSG.EvenSmallLie.OmegaEight.Stage2.MinusW

@[expose] noncomputable def invS7 : List ℕ :=
  ((List.range EnS7.m).map (enKey EnS7.D)).filter fun k => k != ID12 && mul12K k k == ID12

theorem invsOf_wM7 : invsOf wM.sE7.keys = invS7 := by
  simp only [invsOf, wM, CFSG.KC.O8.decE_toList_proved, CFSG.KC.O8.mulK_eq_proved, idK_eq, invS7]

theorem invS7_length : invS7.length = 71 := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem roots7 : allRoots 2048 (invsOf wM.sE7.keys) (List.range 4096) = true := by
  have hr : List.range 4096 = (List.range 4096).filter fun _ => true :=
    (List.filter_eq_self.2 fun _ _ => rfl).symm
  have hb : ∀ v < 4096, (2 ^ 4096 - 1 : ℕ).testBit v = (fun _ => true) v := fun v hv => by
    rw [Nat.testBit_two_pow_sub_one]; simp [hv]
  rw [invsOf_wM7, hr, CFSG.KC.O8.allRoots_eqM_proved sw_eq (Nat.sub_one_lt (by positivity)) hb]
  refine all_of_getD invS7_length fun i hi => ?_
  interval_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
theorem second_okM : secondChk wM = true := by
  have hT : sortedK (decE EnS7.D EnS7.m).keys = true := (Enum.of_enumOK sE7_okM).2.1
  simp only [secondChk, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, sE7_okM⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, roots7⟩,
    mE7_okM⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [gensOK, invPair, CFSG.KC.O8.mulK_eq_proved, idK_eq, ← Array.all_toList]
    quickRfl
  · simp only [← Array.all_toList]
    quickRfl
  · simp only [gensOK, Minus.sGens7, slpGens, runK_eq, fpowK_eq, invPair, CFSG.KC.O8.mulK_eq_proved, idK_eq,
      ← Array.all_toList]
    quickRfl
  · simp only [wM, decE_keys_size]
    decide +kernel
  · simp only [wM, gensIn, CFSG.KC.O8.memK_decE_eq_proved hT (by decide +kernel), ← Array.all_toList]
    quickRfl
  · simp only [wM, CFSG.KC.O8.memK_decE_eq_proved hT (by decide +kernel)]
    quickRfl
  · simp only [wM, secondCheckW, CFSG.KC.O8.commCount_eq_proved, decE_keys_size, decE_getD, CFSG.KC.O8.mulK_eq_proved, idK_eq,
      fixLB, CFSG.KC.O8.mulVecK_eq_proved]
    quickRfl
  · simp only [Minus.zK, runK_eq, CFSG.KC.O8.mulK_eq_proved, idK_eq]
    decide +kernel
  · simp only [Minus.zK, runK_eq, fpowK_eq, idK_eq]
    decide +kernel
  · simp only [Minus.zK, runK_eq, fpowK_eq, idK_eq]
    quickRfl
  · simp only [wM, decE_keys_size]
    decide +kernel
  · simp only [wM, gensIn, CFSG.KC.O8.memK_decE_eq_proved hT (by decide +kernel), ← Array.all_toList]
    quickRfl
  · simp only [wM, invFixCheckW, decE_keys_size, decE_getD, CFSG.KC.O8.mulK_eq_proved, idK_eq, fixLB,
      CFSG.KC.O8.mulVecK_eq_proved]
    quickRfl

end CertificateChecks.KernelO8
