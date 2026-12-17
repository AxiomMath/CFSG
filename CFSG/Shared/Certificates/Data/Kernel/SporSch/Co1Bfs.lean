module

public import Certificates.Data.Kernel.SporSch.Co1Bfs
import CFSG.Init.Prelude

namespace CFSG.KS.SporSch.M24
open CFSG.KC.Enum
open CFSG.KS
variable {F : Nat → Nat → Nat} {P : Nat → Nat} {PAR : Nat → Nat} {LAB : Nat → Nat} {W : Nat → Nat} {ng : Nat}

public theorem bfsRowK_succ_eq (h k l c : Nat) :
    bfsRowK F P PAR LAB W ng h (k + 1) l c =
      if W (h * ng + l) < c then
        (if P (W (h * ng + l)) = F (P h) l then bfsRowK F P PAR LAB W ng h k (l + 1) c else 0)
      else if W (h * ng + l) = c ∧ P c = F (P h) l ∧ PAR c = h ∧ LAB c = l then
        bfsRowK F P PAR LAB W ng h k (l + 1) (c + 1)
      else 0 := by
  show strictN (W (Nat.add (Nat.mul h ng) l)) (fun w => strictN (F (P h) l) fun y =>
      nIf(Nat.blt w c, nIf(Nat.beq (P w) y, bfsRowK F P PAR LAB W ng h k (Nat.succ l) c, nat_lit 0),
        nIf(bAnd(Nat.beq w c, bAnd(Nat.beq (P c) y, bAnd(Nat.beq (PAR c) h, Nat.beq (LAB c) l))),
          bfsRowK F P PAR LAB W ng h k (Nat.succ l) (Nat.succ c), nat_lit 0))) = _
  simp only [QMdlK.strictN_q, nIf_eq, KC.C690.gcBA, Nat.blt_eq, Nat.beq_eq, Bool.and_eq_true]
  rfl

end CFSG.KS.SporSch.M24

namespace CFSG.KS.SporSch.M24
open CFSG.KC.Enum
open CFSG.KS
variable {F : Nat → Nat → Nat} {P : Nat → Nat} {PAR : Nat → Nat} {LAB : Nat → Nat} {W : Nat → Nat} {ng : Nat}

public theorem co1Bfs_bfsRunK_succ (cap fuel h c : Nat) :
    bfsRunK F P PAR LAB W ng cap (fuel + 1) h c =
      if h < c ∧ c < cap then
        (if bfsRowK F P PAR LAB W ng h ng 0 c = 0 then 0
         else bfsRunK F P PAR LAB W ng cap fuel (h + 1) (bfsRowK F P PAR LAB W ng h ng 0 c))
      else c := by
  show nIf(bAnd(Nat.blt h c, Nat.blt c cap),
      strictN (bfsRowK F P PAR LAB W ng h ng (nat_lit 0) c) fun c' =>
        nIf(Nat.beq c' (nat_lit 0), nat_lit 0, bfsRunK F P PAR LAB W ng cap fuel (Nat.succ h) c'), c) = _
  simp only [QMdlK.strictN_q, nIf_eq, KC.C690.gcBA, Nat.blt_eq, Nat.beq_eq, Bool.and_eq_true]

end CFSG.KS.SporSch.M24
