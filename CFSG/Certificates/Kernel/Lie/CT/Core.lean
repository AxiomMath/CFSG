module

public import CFSG.Certificates.Kernel.Common.Loop

public section

namespace CFSG.KLie.CT

@[expose] noncomputable def andB (a b : Bool) : Bool := Bool.rec false b a
@[expose] noncomputable def orB (a b : Bool) : Bool := Bool.rec b true a
@[expose] noncomputable def notB (a : Bool) : Bool := Bool.rec true false a

@[expose] noncomputable def pw2 (w : Nat) : Nat := Nat.shiftLeft (nat_lit 1) w

@[expose] noncomputable def maskN (w : Nat) : Nat := Nat.sub (pw2 w) (nat_lit 1)

@[expose] noncomputable def fget (X i w : Nat) : Nat :=
  Nat.land (Nat.shiftRight X (Nat.mul i w)) (maskN w)

@[expose] noncomputable def bit (X i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight X i) (nat_lit 1)) (nat_lit 1)

@[expose] noncomputable def allN (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i ih => andB (f i) ih) n

@[expose] noncomputable def anyN (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) false (fun i ih => orB (f i) ih) n

@[expose] noncomputable def orN (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i ih => Nat.lor (f i) ih) n

@[expose] noncomputable def sumN (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i ih => Nat.add (f i) ih) n

@[expose] noncomputable def prodN (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 1) (fun i ih => Nat.mul (f i) ih) n

@[expose] noncomputable def maxN (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (nat_lit 0)
    (fun i ih => Bool.rec (motive := fun _ => Nat) ih (f i) (Nat.blt ih (f i))) n

@[expose] noncomputable def popc (w X : Nat) : Nat :=
  sumN w fun i => Nat.land (Nat.shiftRight X i) (nat_lit 1)

@[expose] noncomputable def dvdB (n m : Nat) : Bool :=
  andB (Nat.blt (nat_lit 0) n) (Nat.beq (Nat.mod m n) (nat_lit 0))

@[expose] noncomputable def sl (n : Nat) : Nat :=
  Nat.mul (pw2 n) (Nat.sub (pw2 (Nat.add n n)) (nat_lit 1))

@[expose] noncomputable def v2is (N e : Nat) : Bool :=
  andB (Nat.beq (Nat.land N (maskN e)) (nat_lit 0)) (bit N e)

@[expose] noncomputable def v2s (d : Nat) : Nat :=
  (fun l => Nat.add (Nat.land (Nat.shiftRight l (nat_lit 1)) (nat_lit 1))
      (Nat.add (Nat.mul (nat_lit 2) (Nat.land (Nat.shiftRight l (nat_lit 2)) (nat_lit 1)))
        (Nat.mul (nat_lit 3) (Nat.land (Nat.shiftRight l (nat_lit 3)) (nat_lit 1)))))
    (Nat.sub d (Nat.land d (Nat.sub d (nat_lit 1))))

@[expose] noncomputable def hitMask (eps X N : Nat) : Nat :=
  orN (Nat.succ N) fun n =>
    Bool.rec (motive := fun _ => Nat) (nat_lit 0)
      (orN (Nat.succ n) fun d =>
        Bool.rec (motive := fun _ => Nat) (nat_lit 0) (pw2 (Nat.add (Nat.mul (nat_lit 16) n) d))
          (andB (dvdB d n) (Nat.beq (Nat.mul (Nat.mul eps (sl n)) d) X)))
      (Nat.ble (nat_lit 2) n)

@[expose] noncomputable def lorL (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) (nat_lit 0) (fun a _ ih => Nat.lor a ih) L

@[expose] noncomputable def bitsOf (L : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) (nat_lit 0) (fun a _ ih => Nat.lor (pw2 a) ih) L

end CFSG.KLie.CT

end

namespace CFSG.KC.HeAutK
open CFSG.KLie.CT (anyN andB orB notB)

public theorem _root_.CertificateChecks.KernelCo1B.andB_eq_and (a b : Bool) : andB a b = (a && b) := by cases a <;> rfl

end CFSG.KC.HeAutK

namespace CFSG.KC.GMS.CzJ
open CFSG.KLie.CT

public theorem _root_.CFSG.KC.SortTree.andB_true_iff {a b : Bool} : andB a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp [andB]

end CFSG.KC.GMS.CzJ

namespace CFSG.KC.HeAutK
open CFSG.KLie.CT (anyN andB orB notB)

public theorem oB_eq (a b : Bool) : orB a b = (a || b) := by cases a <;> rfl

end CFSG.KC.HeAutK

namespace CFSG.KC.BfsPin

public theorem anyN_eq (N : Nat) (f : Nat → Bool) : CFSG.KLie.CT.anyN N f = (List.range N).any f := by
  induction N with
  | zero => rfl
  | succ N ih =>
    change CFSG.KLie.CT.orB (f N) (CFSG.KLie.CT.anyN N f) = _
    rw [ih, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_comm]
    cases f N <;> rfl

end CFSG.KC.BfsPin

namespace CFSG.KC.GMS.CzJ
open CFSG.KLie.CT

public theorem _root_.CFSG.KC.U45.notB45 {a : Bool} : notB a = true ↔ a = false := by
  cases a <;> simp [notB]

end CFSG.KC.GMS.CzJ

namespace CFSG.KC.B0SuzK

public theorem beq_false_of_notB {a b : Nat} (h : CFSG.KLie.CT.notB (Nat.beq a b) = true) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · rw [hb] at h
    exact absurd h (by decide)

end CFSG.KC.B0SuzK

namespace CFSG.KC.FixBoundK.Pair
open CFSG.KLie.CT

public theorem fbkP_allN {n : Nat} {f : Nat → Bool} : allN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro h i hi
      cases hf : f n
      · have h' : andB (f n) (allN n f) = true := h
        rw [hf] at h'
        exact absurd h' Bool.false_ne_true
      · have h' : andB (f n) (allN n f) = true := h
        rw [hf] at h'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · exact ih.1 h' i hi
        · rw [hi]
          exact hf
    · intro h
      have h' : andB (f n) (allN n f) = andB true true := by
        rw [h n (Nat.lt_succ_self n), ih.2 fun i hi => h i (Nat.lt_succ_of_lt hi)]
      exact h'

end CFSG.KC.FixBoundK.Pair

namespace CFSG.KC.L34K

public theorem _root_.CFSG.KC.Co1LeafP.lp_andB {a b : Bool} (h : CFSG.KLie.CT.andB a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all [CFSG.KLie.CT.andB]

end CFSG.KC.L34K

namespace CFSG.KC.HeAutK
open CFSG.KLie.CT (anyN andB orB notB)

public theorem _root_.CFSG.KC.O8.PA.ctNotB_eq (a : Bool) : notB a = !a := by cases a <;> rfl

end CFSG.KC.HeAutK

namespace CFSG.KC.GMS.CzJ
open CFSG.KLie.CT

public theorem _root_.CFSG.Sporadic.Co1.Module.Odd.orB73 {a b : Bool} : orB a b = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> simp [orB]

end CFSG.KC.GMS.CzJ

namespace CFSG.KC.F2W
open CFSG.KLie.CT

public theorem _root_.CFSG.KC.U62P.Snd.orN0_eq (f : Nat → Nat) : orN 0 f = 0 := rfl

end CFSG.KC.F2W

namespace CFSG.KC.L34Aut

public theorem andB_false {a b : Bool} (h : CFSG.KLie.CT.andB a b = false) : a = false ∨ b = false := by
  cases a <;> cases b <;> simp_all [CFSG.KLie.CT.andB]

end CFSG.KC.L34Aut

namespace CFSG.KC.CTIBq.Aux
open CFSG.KLie.CT

public theorem _root_.CFSG.KC.F2Mat.bit_eq_testBit (X i : Nat) : bit X i = X.testBit i := by
  change Nat.beq ((X >>> i) &&& 1) 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  exact Bool.eq_iff_iff.2 (by simp only [Nat.beq_eq, decide_eq_true_eq])

end CFSG.KC.CTIBq.Aux

namespace CertificateChecks.KernelLC.Step44Check
open CFSG.KLie.CT (sumN)
set_option maxRecDepth 400000
set_option Elab.async false

public theorem sumN_congrV {n : Nat} {f g : Nat → Nat} (h : ∀ k < n, f k = g k) : sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f n + sumN n f = g n + sumN n g
    rw [h n (Nat.lt_succ_self n), ih fun k hk => h k (Nat.lt_succ_of_lt hk)]

end CertificateChecks.KernelLC.Step44Check

namespace CFSG.KC.BfsPin
open CFSG.KLie.CT (fget pw2 maskN orN)

public theorem testBit_pw2 (s i : Nat) : (pw2 s).testBit i = decide (s = i) := by
  change (1 <<< s).testBit i = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

end CFSG.KC.BfsPin

namespace CFSG.KC.Co1B
open CFSG.KLie.CT
set_option maxRecDepth 100000

public theorem fixImp_andB (a b : Bool) : andB a b = true ↔ a = true ∧ b = true := by
  cases a <;> simp [andB]

end CFSG.KC.Co1B

namespace CFSG.KC.Co1M
open CFSG.KLie.CT

public theorem orB_true {a b : Bool} (h : orB a b = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all [orB]

end CFSG.KC.Co1M

namespace CertificateChecks.KernelLC.L34RC
open CFSG.KLie.CT (andB orB notB)
set_option maxRecDepth 400000

public theorem nf_of {a : Bool} (h : notB a = false) : a = true := by
  cases a
  · exact absurd h (by decide)
  · rfl

end CertificateChecks.KernelLC.L34RC

namespace CFSG.KC.CTIBq.Aux
open CFSG.KLie.CT

public theorem _root_.CFSG.KC.Co1LeafP.lp_pw2 (w : Nat) : pw2 w = 2 ^ w := Nat.one_shiftLeft w

end CFSG.KC.CTIBq.Aux

namespace CertificateChecks.KernelCo2W11
open CFSG.KLie.CT

public theorem ob_notB {b : Bool} (h : notB b = true) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

end CertificateChecks.KernelCo2W11

namespace CFSG.KC.Co1M
open CFSG.KLie.CT

public theorem _root_.CFSG.KC.FixBoundK.Pair.fbkP_notBeq {a b : Nat} (h : notB (Nat.beq a b) = true) : a ≠ b := by
  cases e : Nat.beq a b
  · exact Nat.ne_of_beq_eq_false e
  · rw [e] at h
    simp [notB] at h

end CFSG.KC.Co1M

namespace CFSG.KC.Fi22RkS
open CFSG.KC.BfsPin
open CFSG.KLie.CT (orB notB anyN sumN)

public theorem _root_.CFSG.KC.O8.PA.ctAnyN_iff {N : Nat} {f : Nat → Bool} : anyN N f = true ↔ ∃ i < N, f i = true := by
  rw [anyN_eq, List.any_eq_true]
  simp

end CFSG.KC.Fi22RkS

namespace CFSG.KC.Leech
open CFSG.KLie.CT

public theorem _root_.CFSG.KC.Co1Sub.allN_iff' (n : Nat) (f : Nat → Bool) : allN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | succ n ih =>
    change andB (f n) (allN n f) = true ↔ _
    rw [CertificateChecks.KernelCo1B.andB_eq_and, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h2 i hi
      · exact h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

end CFSG.KC.Leech

namespace CFSG.KC.FixBoundK.Pair
open CFSG.KLie.CT

public theorem fbkP_anyN {n : Nat} {f : Nat → Bool} (h : anyN n f = true) : ∃ i < n, f i = true := by
  induction n with
  | zero => exact absurd h Bool.false_ne_true
  | succ n ih =>
    rcases Co1M.orB_true h with h1 | h1
    · exact ⟨n, Nat.lt_succ_self n, h1⟩
    · obtain ⟨i, hi, hi'⟩ := ih h1
      exact ⟨i, Nat.lt_succ_of_lt hi, hi'⟩

end CFSG.KC.FixBoundK.Pair

namespace CFSG.KC.CTIBq.Aux
open CFSG.KLie.CT

public theorem orN_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) : orN n f = orN n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n ||| orN n f) = (g n ||| orN n g)
    rw [h n (Nat.lt_succ_self n), ih fun i hi => h i (Nat.lt_succ_of_lt hi)]

end CFSG.KC.CTIBq.Aux

namespace CFSG.KC.Co1P
open CFSG.KLie.CT

public theorem sumN_succ (n : Nat) (g : Nat → Nat) : sumN (n + 1) g = g n + sumN n g := rfl

end CFSG.KC.Co1P

namespace CFSG.KC.Co1Fix
open CFSG.KLie.CT

public theorem fget_zero (i w : Nat) : fget 0 i w = 0 := by
  unfold fget
  show (0 >>> (i * w)) &&& maskN w = 0
  rw [Nat.zero_shiftRight]
  exact Nat.zero_and _

end CFSG.KC.Co1Fix
