module

public import Certificates.Data.Kernel.Spor.Chain
import CFSG.Init.Data.Nat.Bitwise.Basic
import CFSG.Shared.Certificates.Kernel.Enum.Defs

public section

namespace CFSG.KS.PK

open CFSG.KC.Enum CFSG.KS

@[simp] theorem strictN_eq (y : Nat) (k : Nat → Nat) : strictN y k = k y := by
  cases y <;> rfl

@[simp] theorem strictB_eq (y : Nat) (k : Nat → Bool) : strictB y k = k y := by
  cases y <;> rfl

@[simp] theorem bAnd_eq (a b : Bool) : Bool.rec (motive := fun _ => Bool) false b a = (a && b) := by
  cases a <;> rfl

theorem boolRec_eq {α : Sort _} (c : Bool) (t e : α) :
    Bool.rec (motive := fun _ => α) e t c = (bif c then t else e) := by
  cases c <;> rfl

@[simp] theorem nIf_eq (c : Bool) (t e : Nat) :
    Bool.rec (motive := fun _ => Nat) e t c = (if c = true then t else e) := by
  cases c <;> rfl

@[simp] theorem bIf_eq (c t e : Bool) :
    Bool.rec (motive := fun _ => Bool) e t c = (if c = true then t else e) := by
  cases c <;> rfl

private theorem foldN_rec_eq (f : Nat → Nat → Nat) (h : Nat) : ∀ x : Nat,
    Nat.rec (motive := fun _ => Nat → Nat) (fun s => s)
      (fun h ih s => strictN (foldBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64) s) ih) h x
      = (List.range (h * 64)).foldr f x := by
  induction h with
  | zero => intro x; rfl
  | succ h ih =>
    intro x
    have hs : Nat.rec (motive := fun _ => Nat → Nat) (fun s => s)
        (fun h ih s => strictN (foldBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64) s) ih)
        (h + 1) x
        = strictN (foldBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64) x)
            (Nat.rec (motive := fun _ => Nat → Nat) (fun s => s)
              (fun h ih s => strictN (foldBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64) s) ih)
              h) :=
      rfl
    rw [hs, strictN_eq, ih, SporSch.LyK.foldBlk_eqL, shiftLeft_six h,
      show (h + 1) * 64 = h * 64 + 64 by omega, foldr_range_add f (h * 64) 64 x]

theorem foldN_eq (n : Nat) (f : Nat → Nat → Nat) (s : Nat) :
    foldN n f s = (List.range n).foldr f s := by
  refine Eq.trans (foldN_rec_eq f (Nat.shiftRight n (nat_lit 6))
    (foldBlk (Nat.shiftLeft (Nat.shiftRight n (nat_lit 6)) (nat_lit 6)) f
      (Nat.land n (nat_lit 63)) s)) ?_
  rw [SporSch.LyK.foldBlk_eqL, shiftLeft_six, land_63, shiftRight_six,
    ← foldr_range_add f (n / 64 * 64) (n % 64) s, show n / 64 * 64 + n % 64 = n by omega]

theorem foldUp_eq (n : Nat) (f : Nat → Nat → Nat) (s : Nat) :
    foldUp n f s = (List.range n).foldl (fun s i => f i s) s :=
  (foldN_eq n (fun i s => f (Nat.sub (Nat.sub n (nat_lit 1)) i) s) s).trans
    (foldr_rev_eq_foldl f n s)

theorem allN_eq (n : Nat) (f : Nat → Bool) : allN n f = (List.range n).all f := by
  have hs : allN n f = (allBlk (Nat.shiftLeft (Nat.shiftRight n (nat_lit 6)) (nat_lit 6)) f
      (Nat.land n (nat_lit 63)) &&
        Nat.rec (motive := fun _ => Bool) true
          (fun h ih => Bool.rec (motive := fun _ => Bool) false ih
            (allBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64)))
          (Nat.shiftRight n (nat_lit 6))) :=
    rfl
  rw [hs, Raw.Orb.allN_rec_eq, allBlk_eq, shiftLeft_six, land_63, shiftRight_six, Bool.and_comm,
    ← all_range_add f (n / 64 * 64) (n % 64), show n / 64 * 64 + n % 64 = n by omega]

theorem allN_iff {n : Nat} {f : Nat → Bool} : allN n f = true ↔ ∀ i < n, f i = true := by
  rw [allN_eq, List.all_eq_true]
  exact ⟨fun h i hi => h i (List.mem_range.2 hi), fun h x hx => h x (List.mem_range.1 hx)⟩

theorem fld_eq (x o w : Nat) : Nat.land (Nat.shiftRight x o) (mask w) = x / 2 ^ o % 2 ^ w := by
  rw [show Nat.shiftRight x o = x / 2 ^ o from Nat.shiftRight_eq_div_pow x o, land_mask]

theorem pg_eq (w p i : Nat) : pg w (mask w) p i = p / 2 ^ (w * i) % 2 ^ w :=
  fld_eq p (w * i) w

theorem blk_eq (T b j : Nat) : blk T b (mask b) j = T / 2 ^ (b * j) % 2 ^ b :=
  fld_eq T (b * j) b

theorem shiftRight_eq_zero_iff (x k : Nat) : Nat.shiftRight x k = 0 ↔ x < 2 ^ k := by
  rw [show Nat.shiftRight x k = x / 2 ^ k from Nat.shiftRight_eq_div_pow x k]
  exact Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)

end CFSG.KS.PK

end
