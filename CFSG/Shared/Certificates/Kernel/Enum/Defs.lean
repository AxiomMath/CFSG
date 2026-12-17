module

public import CFSG.Certificates.Kernel.Enum.Defs
import CFSG.Init.Data.Nat.Bitwise.Basic

namespace CFSG.KS.Raw.Orb
open CFSG.KC.Enum
open CFSG.KS

public theorem allN_rec_eq (f : Nat → Bool) (h : Nat) :
    Nat.rec (motive := fun _ => Bool) true
      (fun h ih => Bool.rec (motive := fun _ => Bool) false ih
        (allBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64))) h
      = (List.range (h * 64)).all f := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have hs : Nat.rec (motive := fun _ => Bool) true
        (fun h ih => Bool.rec (motive := fun _ => Bool) false ih
          (allBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64))) (h + 1)
        = (allBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64) &&
            Nat.rec (motive := fun _ => Bool) true
              (fun h ih => Bool.rec (motive := fun _ => Bool) false ih
                (allBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64))) h) :=
      rfl
    rw [hs, ih, PK.allBlk_eq, shiftLeft_six h, Nat.add_one_mul h 64,
      all_range_add f (h * 64) 64, Bool.and_comm]

end CFSG.KS.Raw.Orb
