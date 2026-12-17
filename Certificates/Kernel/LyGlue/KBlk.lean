module

public import Certificates.Kernel.LyGlue.PtDefs
import CFSG.Certificates.Kernel.BfsPinBaseSound
import CFSG.Certificates.Kernel.Common.Harness
import CFSG.Certificates.Kernel.Spor.PackFld

set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option Elab.async false

public section

namespace CertificateChecks.KernelLy

open CFSG.KC.Enum CFSG.KS CFSG.KC.LyGlue CFSG.Sporadic.Recognition.LyonsSims

@[expose] noncomputable def lyBody (n ng wH : Nat) (F : Nat → Nat) (gpt : Nat → Nat → Nat)
    (H : Nat → Nat) (a : Nat) : Bool :=
  strictB (F a) (fun v => bIf(Nat.beq v (nat_lit 65535), true,
    bAnd(Nat.blt v n, allN ng (fun k => Nat.beq (F (gpt k a)) (pg wH (mask wH) (H k) v)))))

theorem ly_blkOK_eq (deg n ng wH : Nat) (F : Nat → Nat) (gpt : Nat → Nat → Nat) (H : Nat → Nat) :
    blkOK deg n ng wH F gpt H = allN deg (lyBody n ng wH F gpt H) := rfl

theorem k_yBlk0 : allBlk (Nat.mul 7425 0) (lyBody 1080 4 11 FY
    (fun k a => cdPt (uLen k) (sel4 k (encW Ly0.wordU1) (encW Ly0.wordU2) (encW Ly0.wordU3) (encW Ly0.wordU4)) a)
    UH.F) 7425 = true := by quickRfl

theorem k_yBlk1 : allBlk (Nat.mul 7425 1) (lyBody 1080 4 11 FY
    (fun k a => cdPt (uLen k) (sel4 k (encW Ly0.wordU1) (encW Ly0.wordU2) (encW Ly0.wordU3) (encW Ly0.wordU4)) a)
    UH.F) 7425 = true := by quickRfl

theorem k_yBlk2 : allBlk (Nat.mul 7425 2) (lyBody 1080 4 11 FY
    (fun k a => cdPt (uLen k) (sel4 k (encW Ly0.wordU1) (encW Ly0.wordU2) (encW Ly0.wordU3) (encW Ly0.wordU4)) a)
    UH.F) 7425 = true := by quickRfl

theorem k_yBlk3 : allBlk (Nat.mul 7425 3) (lyBody 1080 4 11 FY
    (fun k a => cdPt (uLen k) (sel4 k (encW Ly0.wordU1) (encW Ly0.wordU2) (encW Ly0.wordU3) (encW Ly0.wordU4)) a)
    UH.F) 7425 = true := by quickRfl

theorem k_yBlk4 : allBlk (Nat.mul 7425 4) (lyBody 1080 4 11 FY
    (fun k a => cdPt (uLen k) (sel4 k (encW Ly0.wordU1) (encW Ly0.wordU2) (encW Ly0.wordU3) (encW Ly0.wordU4)) a)
    UH.F) 7425 = true := by quickRfl

theorem k_yBlk5 : allBlk (Nat.mul 7425 5) (lyBody 1080 4 11 FY
    (fun k a => cdPt (uLen k) (sel4 k (encW Ly0.wordU1) (encW Ly0.wordU2) (encW Ly0.wordU3) (encW Ly0.wordU4)) a)
    UH.F) 7425 = true := by quickRfl

theorem k_yBlk6 : allBlk (Nat.mul 7425 6) (lyBody 1080 4 11 FY
    (fun k a => cdPt (uLen k) (sel4 k (encW Ly0.wordU1) (encW Ly0.wordU2) (encW Ly0.wordU3) (encW Ly0.wordU4)) a)
    UH.F) 7425 = true := by quickRfl

theorem k_yBlk7 : allBlk (Nat.mul 7425 7) (lyBody 1080 4 11 FY
    (fun k a => cdPt (uLen k) (sel4 k (encW Ly0.wordU1) (encW Ly0.wordU2) (encW Ly0.wordU3) (encW Ly0.wordU4)) a)
    UH.F) 7425 = true := by quickRfl

theorem k_yBlk8 : allBlk (Nat.mul 7425 8) (lyBody 1080 4 11 FY
    (fun k a => cdPt (uLen k) (sel4 k (encW Ly0.wordU1) (encW Ly0.wordU2) (encW Ly0.wordU3) (encW Ly0.wordU4)) a)
    UH.F) 7425 = true := by quickRfl

theorem k_yBlk : (strictB (encW Ly0.wordU1) fun e0 => strictB (encW Ly0.wordU2) fun e1 =>
    strictB (encW Ly0.wordU3) fun e2 => strictB (encW Ly0.wordU4) fun e3 =>
    yBlkK e0 e1 e2 e3) = true := by
  simp only [PackFld.strictB_eqP]
  unfold yBlkK
  rw [ly_blkOK_eq]
  have P : ∀ i < 9, allBlk (Nat.mul 7425 i) (lyBody 1080 4 11 FY
      (fun k a => cdPt (uLen k) (sel4 k (encW Ly0.wordU1) (encW Ly0.wordU2) (encW Ly0.wordU3) (encW Ly0.wordU4)) a)
      UH.F) 7425 = true := by
    intro i hi
    interval_cases i
    exacts [k_yBlk0, k_yBlk1, k_yBlk2, k_yBlk3, k_yBlk4, k_yBlk5, k_yBlk6, k_yBlk7, k_yBlk8]
  refine CFSG.KC.BfsPin.allN_intro fun a ha => ?_
  have hb := CFSG.KS.allBlk_spec (P (a / 7425) (by omega)) (a % 7425) (Nat.mod_lt _ (by decide))
  have e : Nat.add (Nat.mul 7425 (a / 7425)) (a % 7425) = a := by
    show 7425 * (a / 7425) + a % 7425 = a
    omega
  rw [e] at hb
  exact hb

theorem k_tBlk : (strictB (encW (Glue.txWords.getD 0 [])) fun e0 =>
    strictB (encW (Glue.txWords.getD 1 [])) fun e1 =>
    strictB (encW (Glue.txWords.getD 2 [])) fun e2 =>
    strictB (encW (Glue.txWords.getD 3 [])) fun e3 =>
    tBlkK e0 e1 e2 e3) = true := by
  decide +kernel

theorem k_neg : (strictB (encW Ly0.wordU2) fun e1 => strictB (encW Ly0.wordU3) fun e2 =>
    strictB (encW Ly0.wordU4) fun e3 => yBlkK e1 e1 e2 e3) = false := by
  decide +kernel

end CertificateChecks.KernelLy

end
