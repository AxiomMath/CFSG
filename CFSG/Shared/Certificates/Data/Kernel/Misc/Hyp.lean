module

public import Certificates.Data.Kernel.Misc.Hyp
import CFSG.Certificates.Kernel.Spor.PK.MiscBase

namespace CFSG.KC.Misc.Hyp
open CFSG.KC.Misc.Lines
open CFSG.KS.PK
open CFSG.KC.Ord
open CFSG.KC.Misc
open CFSG.KC.Misc.O73
set_option exponentiation.threshold 10000

public theorem wordsK_step_eq_self (TP : Nat → Nat) (QB PW h k acc : Nat)
    (h0 : acc ≠ 0) (hlt : h < Nat.shiftRight acc 693)
    (hseen : bitK (Nat.land acc (Nat.sub (Nat.shiftLeft 1 693) 1))
      (at' 10 (TP (Nat.mul 23 k)) (at' 10 QB h)) = true) :
    wordsK.step TP QB PW h k acc = acc := by
  unfold wordsK.step
  simp only [letN_eq]
  have hc0 := wordsK_notB_beq_zero acc h0
  have hc1 : Nat.blt h (Nat.shiftRight acc 693) = true := by rw [Nat.blt_eq]; exact hlt
  simp only [andB_eq, hc0, hc1, Bool.true_and, hseen]

end CFSG.KC.Misc.Hyp

namespace CFSG.KC.Misc.Hyp
open CFSG.KC.Misc.Lines
open CFSG.KS.PK
open CFSG.KC.Ord
open CFSG.KC.Misc
open CFSG.KC.Misc.O73
set_option exponentiation.threshold 10000

public theorem wordsK_step_zero_ge (TP : Nat → Nat) (QB PW h k acc : Nat)
    (hlt : ¬ h < Nat.shiftRight acc 693) :
    wordsK.step TP QB PW h k acc = 0 := by
  unfold wordsK.step
  simp only [letN_eq]
  have hb : Nat.blt h (Nat.shiftRight acc 693) = false := by
    cases hh : Nat.blt h (Nat.shiftRight acc 693)
    · rfl
    · rw [Nat.blt_eq] at hh
      exact absurd hh hlt
  simp only [andB_eq, hb, Bool.and_false]

end CFSG.KC.Misc.Hyp

namespace CFSG.KC.Misc.Hyp
open CFSG.KC.Misc.Lines
open CFSG.KS.PK
open CFSG.KC.Ord
open CFSG.KC.Misc
open CFSG.KC.Misc.O73
set_option exponentiation.threshold 10000

public theorem wordsK_step_eq_zero (TP : Nat → Nat) (QB PW h k acc : Nat)
    (h0 : acc ≠ 0) (hlt : h < Nat.shiftRight acc 693)
    (hns : bitK (Nat.land acc (Nat.sub (Nat.shiftLeft 1 693) 1))
      (at' 10 (TP (Nat.mul 23 k)) (at' 10 QB h)) = false)
    (hchk : (Bool.and (Nat.beq (at' 10 QB (Nat.shiftRight acc 693))
          (at' 10 (TP (Nat.mul 23 k)) (at' 10 QB h)))
        (Nat.beq (at' 20 PW (at' 10 (TP (Nat.mul 23 k)) (at' 10 QB h)))
          (Nat.add (at' 10 QB h) (Nat.mul 1024 (Nat.mul 23 k))))) = false) :
    wordsK.step TP QB PW h k acc = 0 := by
  unfold wordsK.step
  simp only [letN_eq]
  have hc0 := wordsK_notB_beq_zero acc h0
  have hc1 : Nat.blt h (Nat.shiftRight acc 693) = true := by rw [Nat.blt_eq]; exact hlt
  simp only [andB_eq, hc0, hc1, Bool.true_and, hns, hchk]

end CFSG.KC.Misc.Hyp

namespace CFSG.KC.Misc.Hyp
open CFSG.KC.Misc.Lines
open CFSG.KS.PK
open CFSG.KC.Ord
open CFSG.KC.Misc
open CFSG.KC.Misc.O73
set_option exponentiation.threshold 10000

public theorem wordsK_step_eq_new (TP : Nat → Nat) (QB PW h k acc : Nat)
    (h0 : acc ≠ 0) (hlt : h < Nat.shiftRight acc 693)
    (hns : bitK (Nat.land acc (Nat.sub (Nat.shiftLeft 1 693) 1))
      (at' 10 (TP (Nat.mul 23 k)) (at' 10 QB h)) = false)
    (hchk : (Bool.and (Nat.beq (at' 10 QB (Nat.shiftRight acc 693))
          (at' 10 (TP (Nat.mul 23 k)) (at' 10 QB h)))
        (Nat.beq (at' 20 PW (at' 10 (TP (Nat.mul 23 k)) (at' 10 QB h)))
          (Nat.add (at' 10 QB h) (Nat.mul 1024 (Nat.mul 23 k))))) = true) :
    wordsK.step TP QB PW h k acc =
      Nat.add (Nat.lor (Nat.land acc (Nat.sub (Nat.shiftLeft 1 693) 1))
          (Nat.shiftLeft 1 (at' 10 (TP (Nat.mul 23 k)) (at' 10 QB h))))
        (Nat.shiftLeft (Nat.succ (Nat.shiftRight acc 693)) 693) := by
  unfold wordsK.step
  simp only [letN_eq]
  have hc0 := wordsK_notB_beq_zero acc h0
  have hc1 : Nat.blt h (Nat.shiftRight acc 693) = true := by rw [Nat.blt_eq]; exact hlt
  simp only [andB_eq, hc0, hc1, Bool.true_and, hns, hchk]

end CFSG.KC.Misc.Hyp
