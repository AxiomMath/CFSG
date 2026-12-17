module

public import Init

macro "fld(" r:term ", " o:term ", " m:term ")" : term =>
  `(Nat.land (Nat.shiftRight $r $o) $m)

macro "bAnd(" a:term ", " b:term ")" : term =>
  `(Bool.rec (motive := fun _ => Bool) false $b $a)

macro "nIf(" c:term ", " t:term ", " e:term ")" : term =>
  `(Bool.rec (motive := fun _ => Nat) $e $t $c)

macro "bIf(" c:term ", " t:term ", " e:term ")" : term =>
  `(Bool.rec (motive := fun _ => Bool) $e $t $c)

public section

namespace CFSG.KC.Loop

@[expose] noncomputable def strictN (y : Nat) (k : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (k 0) (fun n _ => k (Nat.succ n)) y

@[expose] noncomputable def allBelow (m hi : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun h ih => bAnd(
    Nat.rec (motive := fun _ => Bool) true (fun l ih2 =>
      bAnd((fun i => bIf(Nat.blt i m, f i, true)) (Nat.add (Nat.shiftLeft h 6) l), ih2)) 64, ih)) hi

@[expose] noncomputable def sumBelow (m hi : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun h ih => Nat.add (
    Nat.rec (motive := fun _ => Nat) 0 (fun l ih2 =>
      Nat.add ((fun i => nIf(Nat.blt i m, f i, 0)) (Nat.add (Nat.shiftLeft h 6) l)) ih2) 64) ih) hi

end CFSG.KC.Loop

end

namespace CFSG.KC.C690

public theorem gcBA (a b : Bool) : bAnd(a, b) = (a && b) := by cases a <;> rfl

end CFSG.KC.C690

namespace CFSG.KS.SporSch.Pf

public theorem band_t {a b : Bool} (h : Bool.rec (motive := fun _ => Bool) false b a = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

end CFSG.KS.SporSch.Pf

namespace CFSG.KS.PF

public theorem shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b

end CFSG.KS.PF

namespace CFSG

public theorem all_range_add (f : Nat → Bool) (a b : Nat) :
    (List.range (a + b)).all f
      = ((List.range a).all f && (List.range b).all fun l => f (a + l)) := by
  simp only [List.range_add, List.all_append, List.all_map, Function.comp_def]

end CFSG

namespace CFSG.Certificates.LCE
open CFSG.KC
open CFSG.KC.Loop

public theorem _root_.CFSG.KS.Ord.strictN_eqO (y : Nat) (k : Nat → Nat) : strictN y k = k y := by
  cases y <;> rfl

end CFSG.Certificates.LCE

namespace CFSG.KS.ON

public theorem bIfE (c t e : Bool) :
    Bool.rec (motive := fun _ => Bool) e t c = if c = true then t else e := by
  cases c <;> rfl

end CFSG.KS.ON

namespace CFSG.KC.Fi24Oct

public theorem _root_.CFSG.KC.SlpM.chk_nIf (c : Bool) (t e : Nat) : Bool.rec (motive := fun _ => Nat) e t c =
    (if c then t else e) := by
  cases c <;> rfl

end CFSG.KC.Fi24Oct

namespace CFSG.KC.B3M

public theorem tmBImp (c t : Bool) : Bool.rec (motive := fun _ => Bool) true t c = (!c || t) := by
  cases c <;> rfl

end CFSG.KC.B3M

namespace CFSG.KS.MaxD2

public theorem bor_e {c x : Bool} (h : Bool.rec (motive := fun _ => Bool) x true c = true) :
    c = true ∨ x = true := by
  cases c
  · exact Or.inr h
  · exact Or.inl rfl

end CFSG.KS.MaxD2

namespace CFSG.KC.EnumSound

end CFSG.KC.EnumSound

namespace CFSG.KC.J4Q

public theorem one_bit (k : Nat) : (1 : Nat).testBit k = decide (k = 0) := by
  rw [← Nat.pow_zero 2, Nat.testBit_two_pow]
  simp [eq_comm]

end CFSG.KC.J4Q

namespace CFSG.KC.B3M

public theorem mmBOr (c e : Bool) : Bool.rec (motive := fun _ => Bool) e true c = (c || e) := by
  cases c <;> rfl

end CFSG.KC.B3M

namespace CFSG.KS.PtC
variable {n : Nat}

public theorem _root_.CFSG.KS.Raw.schP_lt32 (hn : n < 16777216) : n < 2 ^ 32 := Nat.lt_trans hn (by decide)

end CFSG.KS.PtC

namespace CFSG.KC.Misc.HexFlat

public theorem _root_.CFSG.KC.SlpM.chk_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

end CFSG.KC.Misc.HexFlat

namespace CFSG.KC.Co2R3.Snd

public theorem _root_.CFSG.KS.Co2LE.blt_lt' {a b : Nat} (h : Nat.blt a b = true) : a < b := by
  rw [Nat.blt_eq] at h
  exact h

end CFSG.KC.Co2R3.Snd

namespace CFSG.KC.H2119

public theorem _root_.CFSG.KC.GL62.beq_gl {a b : Nat} : Nat.beq a b = true ↔ a = b := Nat.beq_eq_true_eq a b ▸ Iff.rfl

end CFSG.KC.H2119

namespace CFSG.KS.ON

end CFSG.KS.ON

namespace CFSG.KC.J3Tk

public theorem nLEf' {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) (by omega)

end CFSG.KC.J3Tk

namespace CFSG.KC.PcReach

end CFSG.KC.PcReach

namespace CFSG

public theorem foldr_range_succ (h : Nat → Nat → Nat) (k s : Nat) :
    (List.range (k + 1)).foldr h s = h 0 ((List.range k).foldr (fun x y => h (Nat.succ x) y) s) := by
  rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]

end CFSG

namespace CertificateChecks.KernelO8

public theorem bImp {c t : Bool} (h : Bool.rec (motive := fun _ => Bool) true t c = true)
    (hc : c = true) : t = true := by
  subst hc; exact h

end CertificateChecks.KernelO8

namespace CFSG

public theorem shr8_eq (x : Nat) : Nat.shiftRight x 8 = x / 256 := Nat.shiftRight_eq_div_pow x 8

end CFSG

namespace CFSG.KS.PF

public theorem mod_two_pow_mono (n a k : Nat) : n % 2 ^ a ≤ n % 2 ^ (a + k) := by
  have h := Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 (Nat.le_add_right a k))
  rw [← h]
  exact Nat.mod_le _ _

end CFSG.KS.PF

namespace CFSG.KC.WE8K
open CFSG.KC.Loop

public theorem _root_.CFSG.KC.BfsKW.allBelow_ofW {m hi : Nat} {f : Nat → Bool} (h : ∀ i < m, f i = true) :
    allBelow m hi f = true := by
  unfold allBelow
  induction hi with
  | zero => rfl
  | succ b ih =>
    have hin : ∀ l, Nat.rec (motive := fun _ => Bool) true (fun l ih2 =>
        bAnd((fun i => bIf(Nat.blt i m, f i, true)) (Nat.add (Nat.shiftLeft b 6) l), ih2)) l
          = true := by
      intro l
      induction l with
      | zero => rfl
      | succ l ihl =>
        change Bool.rec (motive := fun _ => Bool) false _
          (Bool.rec (motive := fun _ => Bool) true _ (Nat.blt (Nat.add (Nat.shiftLeft b 6) l) m))
          = true
        cases hb : Nat.blt (Nat.add (Nat.shiftLeft b 6) l) m
        · exact ihl
        · rw [h _ (Nat.blt_eq.mp hb)]
          exact ihl
    change Bool.rec (motive := fun _ => Bool) false
      (Nat.rec (motive := fun _ => Bool) true (fun h ih => bAnd(
        Nat.rec (motive := fun _ => Bool) true (fun l ih2 =>
          bAnd((fun i => bIf(Nat.blt i m, f i, true)) (Nat.add (Nat.shiftLeft h 6) l), ih2)) 64, ih)) b)
      (Nat.rec (motive := fun _ => Bool) true (fun l ih2 =>
          bAnd((fun i => bIf(Nat.blt i m, f i, true)) (Nat.add (Nat.shiftLeft b 6) l), ih2)) 64) = true
    rw [hin 64]
    exact ih

end CFSG.KC.WE8K

namespace CFSG.KC.Trace6091

public theorem _root_.CFSG.testBit_toNat2 (b : Bool) (m : Nat) : b.toNat.testBit m = (b && decide (m = 0)) := by
  cases b
  · simp
  · cases m <;> simp [Nat.testBit_succ]

end CFSG.KC.Trace6091

namespace CFSG.KC.Co1BBoundP

public theorem _root_.CFSG.and_one_eq (x : Nat) : x &&& 1 = if x.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.testBit_zero, h]

end CFSG.KC.Co1BBoundP

namespace CFSG.KC.Rep4371X

public theorem _root_.CFSG.KC.GMS.Snd.land3 (x : Nat) : x &&& 3 = x % 4 := Nat.and_two_pow_sub_one_eq_mod x 2

end CFSG.KC.Rep4371X

namespace CFSG.KC.LQT.BW.Pf

public theorem arr_getL (A : Array (List Nat)) (i : Nat) : A[i]! = A.toList.getD i [] := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList,
    List.getD_eq_getElem?_getD]
  rfl

end CFSG.KC.LQT.BW.Pf

namespace CFSG.KC.K3.EP

public theorem _root_.CertificateChecks.MonsterExist.ShortKey.bRec_true {c t e : Bool} : Bool.rec (motive := fun _ => Bool) e t c = true ↔
    (c = true ∧ t = true) ∨ (c = false ∧ e = true) := by
  cases c <;> simp

end CFSG.KC.K3.EP

namespace CFSG.KC.LQT.BW.Pf

end CFSG.KC.LQT.BW.Pf

namespace CFSG

public theorem _root_.CFSG.KC.LQT.FU.take_succ' {l : List Nat} {j : Nat} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hj, Option.getD_some]

end CFSG

namespace CFSG.KC.MTree

public theorem _root_.CFSG.KS.Raw.bIf_of_true {c t e : Bool} (hc : c = true) (h : bIf(c, t, e) = true) : t = true := by
  subst hc
  exact h

end CFSG.KC.MTree

namespace CFSG.ClassicalInvolution.PhanB3.S.Std.Q7

public theorem _root_.CFSG.KS.PK.getElem!_map_range_of_lt {n : Nat} (f : Nat → Nat) {i : Nat} (hi : i < n) :
    ((Array.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ _ (by simpa using hi)]
  simp

end CFSG.ClassicalInvolution.PhanB3.S.Std.Q7

namespace CFSG.KC.TitsDSound

public theorem bNotD (c : Bool) : Bool.rec (motive := fun _ => Bool) true false c = !c := by
  cases c <;> rfl

end CFSG.KC.TitsDSound

namespace CFSG.KC.M24G.SylC

end CFSG.KC.M24G.SylC

namespace CFSG.KC.LQT.W

end CFSG.KC.LQT.W

namespace CFSG.KC.Co2SmithS

public theorem get2_zero (a b : Array Nat) : (#[a, b] : Array (Array Nat))[0]! = a := rfl

end CFSG.KC.Co2SmithS

namespace CFSG.KC.Co2SmithS

public theorem get2_one (a b : Array Nat) : (#[a, b] : Array (Array Nat))[1]! = b := rfl

end CFSG.KC.Co2SmithS

namespace CFSG.KC.BM.B64

public theorem testBit_lt64 {c : Nat} (hc : c < 64) {n : Nat} (hn : 6 ≤ n) : c.testBit n = false := by
  have h : 2 ^ 6 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  exact Nat.testBit_lt_two_pow (by omega)

end CFSG.KC.BM.B64

namespace CFSG.KC.HatA6

public theorem hatXor4 (p q r s : Nat) :
    Nat.xor (Nat.xor p q) (Nat.xor r s) = Nat.xor (Nat.xor p r) (Nat.xor q s) := by
  change (p ^^^ q) ^^^ (r ^^^ s) = (p ^^^ r) ^^^ (q ^^^ s)
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases p.testBit i <;> cases q.testBit i <;> cases r.testBit i <;> cases s.testBit i <;> rfl

end CFSG.KC.HatA6

namespace CFSG.KS.Ord

public theorem dm_eq {d i j : Nat} (hj : j < d) : (d * i + j) / d = i ∧ (d * i + j) % d = j := by
  have hd : 0 < d := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

end CFSG.KS.Ord

namespace CFSG.KD.HN1408.Cent3

public theorem bIf_ne_zero {k : Nat} (h : bIf(Nat.beq k 0, false, true) = true) : k ≠ 0 := by
  rintro rfl
  exact absurd h (by decide)

end CFSG.KD.HN1408.Cent3

namespace CFSG.KD.HN1408.Cent3

public theorem bIf_of_ne_zero {k : Nat} (h : k ≠ 0) : bIf(Nat.beq k 0, false, true) = true := by
  have e : Nat.beq k 0 = false := Bool.eq_false_iff.2 fun h' => h (Nat.eq_of_beq_eq_true h')
  rw [e]

end CFSG.KD.HN1408.Cent3

namespace CFSG

public theorem any_mapL {α β : Type} {l : List α} {f : α → β} {p : β → Bool} {q : α → Bool}
    (h : ∀ a ∈ l, p (f a) = q a) : (l.map f).any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.any_cons, List.any_cons, h x List.mem_cons_self,
      ih fun a ha => h a (List.mem_cons_of_mem x ha)]

end CFSG

namespace CFSG

public theorem bif_f {c t e : Bool} (hc : c = false)
    (h : Bool.rec (motive := fun _ => Bool) e t c = true) : e = true := by
  subst hc
  exact h

end CFSG

namespace CFSG.KC.D4Q2K

public theorem pf_tb_hi16 {p j : Nat} (hp : p < 65536) (hj : 16 ≤ j) : p.testBit j = false := by
  apply Nat.testBit_lt_two_pow
  have : 2 ^ 16 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  exact Nat.lt_of_lt_of_le hp this

end CFSG.KC.D4Q2K

namespace CFSG.KC.D4Q2K

public theorem ck_lt_of_bits {x n : Nat} (h : ∀ i, n ≤ i → x.testBit i = false) : x < 2 ^ n :=
  Nat.lt_pow_two_of_testBit x h

end CFSG.KC.D4Q2K

namespace CFSG.KC.F4NA

end CFSG.KC.F4NA

namespace CFSG

public theorem nIf_tt {c : Bool} (x y : Nat) (h : c = true) :
    Bool.rec (motive := fun _ => Nat) y x c = x := by
  subst h
  rfl

end CFSG

namespace CFSG

public theorem nIf_ff {c : Bool} (x y : Nat) (h : c = false) :
    Bool.rec (motive := fun _ => Nat) y x c = y := by
  subst h
  rfl

end CFSG

namespace CFSG.KC.CTIBq.Aux

public theorem shr_and_one (x t : Nat) : (x >>> t) &&& 1 = if x.testBit t then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ t) with h | h <;> simp [h]

end CFSG.KC.CTIBq.Aux

namespace CFSG.KC.LocalComp.TitsSound

public theorem _root_.CFSG.KC.OrbRow.lvBit_iff (v i : Nat) : (Nat.beq (Nat.land (Nat.shiftRight v i) 1) 1 = true) ↔ v.testBit i = true := by
  rw [Nat.beq_eq]
  show (v >>> i &&& 1 = 1) ↔ _
  rw [Nat.testBit]
  simp [Nat.and_comm]

end CFSG.KC.LocalComp.TitsSound

namespace CFSG.KC.J4Q

public theorem beq_and_two_pow (j k : Nat) :
    Nat.beq (j &&& Nat.shiftLeft (nat_lit 1) k) 0 = !j.testBit k := by
  change Nat.beq (j &&& 1 <<< k) 0 = _
  cases h : j.testBit k
  · have e : j &&& 1 <<< k = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases e : k = i
      · subst e
        simp [h]
      · simp [e]
    rw [e]
    rfl
  · have e : (j &&& 1 <<< k).testBit k = true := by
      rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_self, h]
      rfl
    cases hb : Nat.beq (j &&& 1 <<< k) 0
    · rfl
    · rw [Nat.eq_of_beq_eq_true hb, Nat.zero_testBit] at e
      exact absurd e Bool.false_ne_true

end CFSG.KC.J4Q

namespace CFSG.KS.Raw

end CFSG.KS.Raw

namespace CertificateChecks.KernelOm1

public theorem fld_le (r o m : Nat) : fld(r, o, m) ≤ m := Nat.and_le_right

end CertificateChecks.KernelOm1

namespace CFSG.KC.PcReach

public theorem testBit_lor_shift (S p q : Nat) :
    (Nat.lor S (Nat.shiftLeft 1 p)).testBit q = (S.testBit q || decide (p = q)) := by
  change (S ||| 1 <<< p).testBit q = _
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

end CFSG.KC.PcReach

namespace CFSG.KS.PK

public theorem foldr_rev_eq_foldl (g : Nat → Nat → Nat) (n : Nat) : ∀ s : Nat,
    (List.range n).foldr (fun i s => g (n - 1 - i) s) s
      = (List.range n).foldl (fun s i => g i s) s := by
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    have hf : (fun (x : Nat) (y : Nat) => g (n + 1 - 1 - Nat.succ x) y)
        = (fun (x : Nat) (y : Nat) => g (n - 1 - x) y) := by
      funext x y
      congr 1
      omega
    rw [foldr_range_succ, hf, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih s, Nat.sub_zero, Nat.add_sub_cancel]

end CFSG.KS.PK

namespace CFSG.KC.Co2R3.Snd

public theorem bif_true {c t e : Bool} (h : Bool.rec (motive := fun _ => Bool) e t c = true) :
    (c = true → t = true) ∧ (c = false → e = true) := by
  cases c
  · exact ⟨fun h' => (by cases h'), fun _ => h⟩
  · exact ⟨fun _ => h, fun h' => (by cases h')⟩

end CFSG.KC.Co2R3.Snd

namespace CFSG

public theorem collAux_range_map_get {α : Type} [Inhabited α] (f : Nat → α) {n t : Nat} (h : t < n) :
    ((List.range n).map f)[t]! = f t := by
  rw [getElem!_pos ((List.range n).map f) t (by simp [h])]
  simp

end CFSG

namespace CertificateChecks.KernelSpor.J2Cn

public theorem _root_.CertificateChecks.KernelSporSch.TitsPairs.or2 {a b : Bool} (h : bIf(a, true, b) = true) : (a || b) = true := by
  cases a
  · simpa using h
  · rfl

end CertificateChecks.KernelSpor.J2Cn

namespace CFSG.KS.Fi22LH

public theorem ofFn_get' {n : Nat} (f : Nat → Nat) {k : Nat} (hk : k < n) :
    (Array.ofFn (n := n) fun i => f i.val)[k]! = f k := by
  rw [getElem!_pos _ k (by rw [Array.size_ofFn]; exact hk), Array.getElem_ofFn]

end CFSG.KS.Fi22LH

namespace CFSG.KC.Rep4371X

public theorem land63 (x : Nat) : Nat.land x 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6

end CFSG.KC.Rep4371X

namespace CFSG.KS.PF

public theorem shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

end CFSG.KS.PF

namespace CFSG

public theorem _root_.CFSG.KC.LocalComp.TitsSound.get_set! {a : Array Nat} {i y v : Nat} (hy : y < a.size) :
    (a.set! i v)[y]! = if i = y then v else a[y]! := by
  rw [getElem!_pos _ y (by simpa using hy), getElem!_pos a y hy]
  simp only [Array.set!]
  exact Array.getElem_setIfInBounds hy

end CFSG

namespace CFSG.KC.Co3Bfs

public theorem ofFn_get {α : Type} [Inhabited α] {c : Nat} (f : Nat → α) {j : Nat} (hj : j < c) :
    (Array.ofFn (n := c) fun k => f k.val)[j]! = f j := by
  rw [getElem!_pos _ j (by simpa using hj)]
  simp

end CFSG.KC.Co3Bfs

namespace CFSG

public theorem _root_.CFSG.KS.PK.foldr_range_add (f : Nat → Nat → Nat) (a b s : Nat) :
    (List.range (a + b)).foldr f s =
      (List.range a).foldr f ((List.range b).foldr (fun l s => f (a + l) s) s) := by
  rw [List.range_add, List.foldr_append, List.foldr_map]

end CFSG

namespace CFSG.KC.Co2R3.Snd

public theorem _root_.CFSG.Certificates.TwDce.beq_t {a b : Nat} (h : a = b) : Nat.beq a b = true := by
  rw [Nat.beq_eq]
  exact h

end CFSG.KC.Co2R3.Snd

namespace CertificateChecks.KernelCo3Pair

public theorem and3 {a b c : Bool} (h : (a && b && c) = true) : a = true ∧ b = true ∧ c = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end CertificateChecks.KernelCo3Pair

namespace CFSG.KS.PF

public theorem iteF {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  simp [h]

end CFSG.KS.PF

namespace CFSG.KS.PF

public theorem iteT {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

end CFSG.KS.PF

namespace CFSG.KC.GMS.CzJ

public theorem getD_map' {α β : Type} (f : α → β) (l : List α) (d : α) (n : Nat) :
    (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

end CFSG.KC.GMS.CzJ

namespace CFSG.KC.GMS.NG

public theorem getD_of_lt {α : Type} (l : List α) (d : α) {i : Nat} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

end CFSG.KC.GMS.NG

namespace CFSG

public theorem toList_getD (a : Array Nat) (j : Nat) : a.toList.getD j 0 = a.getD j 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

end CFSG

namespace CFSG.KC.LQT.BC.Pf

public theorem getD_map_lt {f : Nat → Nat} {l : List Nat} {i : Nat} (hi : i < l.length) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

end CFSG.KC.LQT.BC.Pf

namespace CFSG.KS.TBfs

public theorem forIn_list_yield {α β : Type} (xs : List α) (init : β) (f : α → β → Id (ForInStep β))
    (P : Nat → β → Prop)
    (h : ∀ j (hj : j < xs.length), ∀ b, P j b →
      ∃ b', f xs[j] b = pure (ForInStep.yield b') ∧ P (j + 1) b')
    (h0 : P 0 init) : P xs.length (Id.run (forIn xs init f)) := by
  induction xs generalizing init P with
  | nil => simpa using h0
  | cons x xs ih =>
    rw [List.forIn_cons]
    obtain ⟨b', hb, hP⟩ := h 0 (by simp) init h0
    simp only [List.getElem_cons_zero] at hb
    rw [hb]
    have := ih b' (fun j b => P (j + 1) b) (fun j hj b hbj => by
      obtain ⟨b'', e, p⟩ := h (j + 1) (by simp; omega) b hbj
      exact ⟨b'', by simpa using e, p⟩) hP
    simpa using this

end CFSG.KS.TBfs

namespace CertificateChecks.KernelCo3K

public theorem beqF {a b : Nat} (h : bIf(Nat.beq a b, false, true) = true) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · rw [e] at h
    exact absurd h Bool.false_ne_true

end CertificateChecks.KernelCo3K

namespace CFSG.KS.Fi22Gen

public theorem getD_mem {W : List (List Nat)} {c : Nat} (hc : c < W.length) : W.getD c [] ∈ W := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  exact List.getElem_mem hc

end CFSG.KS.Fi22Gen

namespace CFSG.KC.U6.Pk

public theorem nIf_one (b : Bool) : nIf(b, 1, 0) = if b = true then 1 else 0 := by cases b <;> rfl

end CFSG.KC.U6.Pk

namespace CFSG.Sporadic.Fi23.Native.BfsSpec

public theorem getElem!_map_range {α : Type} [Inhabited α] {n i : Nat} (g : Nat → α) (h : i < n) :
    ((Array.range n).map g)[i]! = g i := by
  rw [getElem!_pos _ _ (by rw [Array.size_map, Array.size_range]; exact h), Array.getElem_map,
    Array.getElem_range]

end CFSG.Sporadic.Fi23.Native.BfsSpec

namespace CFSG.KC.Co2Eleven.Snd

public theorem getD_map_range (g : Nat → Nat) {N k : Nat} (hk : k < N) :
    ((List.range N).map g).getD k 0 = g k := by
  simp [List.getD_eq_getElem?_getD, hk]

end CFSG.KC.Co2Eleven.Snd

namespace CFSG.KC.HeB
open CFSG.KC
open CFSG.KC.Loop

public theorem allBelow_of {m : Nat} {f : Nat → Bool} (h : ∀ i < m, f i = true) (hi : Nat) :
    allBelow m hi f = true := by
  have hg : ∀ i : Nat, (Bool.rec (motive := fun _ => Bool) true (f i) (Nat.blt i m)) = true := by
    intro i
    cases hb : Nat.blt i m
    · rfl
    · exact h i (Nat.le_of_ble_eq_true hb)
  have inner : ∀ c k : Nat, Nat.rec (motive := fun _ => Bool) true (fun l ih2 =>
      Bool.rec (motive := fun _ => Bool) false ih2
        (Bool.rec (motive := fun _ => Bool) true (f (Nat.add c l)) (Nat.blt (Nat.add c l) m))) k
      = true := by
    intro c k
    induction k with
    | zero => rfl
    | succ k ih =>
      change Bool.rec (motive := fun _ => Bool) false _
        (Bool.rec (motive := fun _ => Bool) true (f (Nat.add c k)) (Nat.blt (Nat.add c k) m)) = true
      rw [hg]
      exact ih
  induction hi with
  | zero => rfl
  | succ hi ih =>
    change Bool.rec (motive := fun _ => Bool) false _ _ = true
    rw [inner]
    exact ih

end CFSG.KC.HeB

namespace CFSG.KS.CH

public theorem getD_ofFn {m : Nat} {f : Nat → Nat} {x : Nat} (hx : x < m) :
    (Array.ofFn (n := m) fun i => f i.val)[x]! = f x := by
  rw [getElem!_pos _ x (by simpa using hx), Array.getElem_ofFn]

end CFSG.KS.CH
