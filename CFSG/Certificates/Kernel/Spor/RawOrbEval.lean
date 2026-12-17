module

public import Certificates.Data.Kernel.Spor.Chain
import CFSG.Init.Data.Nat.Bitwise.Basic
import CFSG.Init.Data.List.Basic
import CFSG.Shared.Certificates.Kernel.Enum.Defs

public section

namespace CFSG.KS.Raw.Orb

open CFSG.KC.Enum CFSG.KS

theorem strictB_eq (y : Nat) (k : Nat → Bool) : strictB y k = k y := by
  cases y <;> rfl

theorem bAnd_eq (a b : Bool) : Bool.rec (motive := fun _ => Bool) false b a = (a && b) := by
  cases a <;> rfl

theorem bIf_eq (c t e : Bool) :
    Bool.rec (motive := fun _ => Bool) e t c = (if c = true then t else e) := by
  cases c <;> rfl

theorem foldN_rec_eq (f : Nat → Nat → Nat) (h : Nat) : ∀ x : Nat,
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
    rw [hs, QMdlK.strictN_q, ih, SporSch.LyK.foldBlk_eqL, shiftLeft_six h,
      Nat.add_one_mul h 64, PK.foldr_range_add f (h * 64) 64 x]

theorem foldN_eq (n : Nat) (f : Nat → Nat → Nat) (s : Nat) :
    foldN n f s = (List.range n).foldr f s := by
  refine Eq.trans (foldN_rec_eq f (Nat.shiftRight n (nat_lit 6))
    (foldBlk (Nat.shiftLeft (Nat.shiftRight n (nat_lit 6)) (nat_lit 6)) f
      (Nat.land n (nat_lit 63)) s)) ?_
  rw [SporSch.LyK.foldBlk_eqL, shiftLeft_six, land_63, shiftRight_six,
    ← PK.foldr_range_add f (n / 64 * 64) (n % 64) s, Nat.div_add_mod' n 64]

theorem foldUp_eq (n : Nat) (f : Nat → Nat → Nat) (s : Nat) :
    foldUp n f s = (List.range n).foldl (fun s i => f i s) s :=
  (foldN_eq n (fun i s => f (Nat.sub (Nat.sub n (nat_lit 1)) i) s) s).trans
    (PK.foldr_rev_eq_foldl f n s)

theorem allN_eq (n : Nat) (f : Nat → Bool) : allN n f = (List.range n).all f := by
  have hs : allN n f = (allBlk (Nat.shiftLeft (Nat.shiftRight n (nat_lit 6)) (nat_lit 6)) f
      (Nat.land n (nat_lit 63)) &&
        Nat.rec (motive := fun _ => Bool) true
          (fun h ih => Bool.rec (motive := fun _ => Bool) false ih
            (allBlk (Nat.shiftLeft h (nat_lit 6)) f (nat_lit 64)))
          (Nat.shiftRight n (nat_lit 6))) :=
    rfl
  rw [hs, allN_rec_eq, PK.allBlk_eq, shiftLeft_six, land_63, shiftRight_six, Bool.and_comm,
    ← all_range_add f (n / 64 * 64) (n % 64), Nat.div_add_mod' n 64]

theorem allN_iff {n : Nat} {f : Nat → Bool} : allN n f = true ↔ ∀ i < n, f i = true := by
  rw [allN_eq, List.all_eq_true]
  exact ⟨fun h i hi => h i (List.mem_range.2 hi), fun h x hx => h x (List.mem_range.1 hx)⟩

theorem fld_eq (x o w : Nat) : Nat.land (Nat.shiftRight x o) (mask w) = x / 2 ^ o % 2 ^ w := by
  have e : Nat.shiftRight x o = x / 2 ^ o := Nat.shiftRight_eq_div_pow x o
  rw [e, PK.land_mask]

theorem pg_eq (w p i : Nat) : pg w (mask w) p i = p / 2 ^ (w * i) % 2 ^ w :=
  fld_eq p (w * i) w

end CFSG.KS.Raw.Orb

end

namespace CertificateChecks.KernelJ2Vert.Split
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
set_option maxRecDepth 400000

public theorem all_range_eq {k : Nat} {P Q : Nat → Bool} (h : ∀ j < k, P j = Q j) :
    (List.range k).all P = allN k Q := by
  rw [Bool.eq_iff_iff, List.all_eq_true, CFSG.KS.Raw.Orb.allN_iff]
  constructor
  · intro hp j hj
    rw [← h j hj]
    exact hp j (List.mem_range.2 hj)
  · intro hq j hj
    have hj' := List.mem_range.1 hj
    rw [h j hj']
    exact hq j hj'

end CertificateChecks.KernelJ2Vert.Split
