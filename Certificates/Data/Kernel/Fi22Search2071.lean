module

public import Certificates.Data.Kernel.Fi22Nbr3153
public import Certificates.Data.Kernel.Fi22ColChunk
public import Certificates.Data.CFSGNative.FischerOddCore.Checks

public section

namespace CFSG.KC.S2071

open CFSG.KC.Enum CFSG.KC.N3153 CFSG.Sporadic.FischerOddCore.Native

@[expose] noncomputable def wd (D j : Nat) : Nat :=
  fld(D, Nat.mul (nat_lit 64) j, nat_lit 18446744073709551615)

@[expose] noncomputable def allL (l : List Nat) (f : Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => bAnd(f a, ih)) l

@[expose] noncomputable def lenL (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) (nat_lit 0) (fun _ _ ih => Nat.add ih (nat_lit 1)) l

@[expose] noncomputable def getL (l : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => nat_lit 0)
    (fun a _ ih i => nIf(Nat.beq i (nat_lit 0), a, ih (Nat.sub i (nat_lit 1)))) l

@[expose] noncomputable def memL (l : List Nat) (x : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => bIf(Nat.beq a x, true, ih)) l

@[expose] noncomputable def eqL (l : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool)
    (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
    (fun a _ ih m => List.rec (motive := fun _ => Bool) false
      (fun b m' _ => bAnd(Nat.beq a b, ih m')) m) l

@[expose] noncomputable def kidsOK (nodes : Array SNode) (N : SNode) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun rk _ ih =>
    bAnd(Nat.blt rk.2 nodes.size, bAnd(eqL (nodes[rk.2]!).pre (N.pre ++ [rk.1]), ih))) N.kids

@[expose] noncomputable def repsL (N : SNode) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun rk _ ih => rk.1 :: ih) N.kids

@[expose] noncomputable def recStep (n : Nat) (PL : Nat → Nat) (N : SNode) (e s : Nat) : Nat :=
  strictN (fld(e, nat_lit 0, nat_lit 65535)) fun w =>
  strictN (fld(e, nat_lit 16, nat_lit 65535)) fun p =>
  strictN (fld(e, nat_lit 32, nat_lit 65535)) fun g =>
    Nat.add (Nat.lor (Nat.sub s (Nat.land s (nat_lit 1)))
        (Nat.shiftLeft (nat_lit 1) (Nat.add w (nat_lit 1))))
      (nIf(Nat.beq (Nat.land s (nat_lit 1)) (nat_lit 1),
        nIf(Nat.blt w n,
          nIf(Nat.beq (fld(e, nat_lit 48, nat_lit 1)) (nat_lit 1),
            nIf(memL (repsL N) w, nat_lit 1, nat_lit 0),
            nIf(Nat.beq (fld(s, Nat.add p (nat_lit 1), nat_lit 1)) (nat_lit 1),
              nIf(Nat.blt g (lenL N.pool),
                nIf(Nat.beq (pg (nat_lit 12) (nat_lit 4095) (PL (getL N.pool g)) p) w,
                  nat_lit 1, nat_lit 0), nat_lit 0), nat_lit 0)), nat_lit 0), nat_lit 0))

@[expose] noncomputable def recMask (n : Nat) (PL : Nat → Nat) (N : SNode) (D : Nat) : Nat :=
  strictN (wd D (nat_lit 0)) fun m =>
    foldN m (fun i s => recStep n PL N (wd D (Nat.sub m i)) s) (nat_lit 1)

@[expose] noncomputable def branchK (n : Nat) (S : Nat → Nat) (T : Nat) (PL : Nat → Nat)
    (np : Nat) (nodes : Array SNode) (k col D : Nat) (N : SNode) : Bool :=
  bAnd(Nat.beq N.out (nat_lit 0),
  bAnd(allL N.pool (fun j => Nat.blt j np),
  bAnd(allL N.pool (fun j => allL N.pre (fun x => Nat.beq (pg (nat_lit 12) (nat_lit 4095) (PL j) x) x)),
  bAnd(kidsOK nodes N,
  strictB (recMask n PL N D) fun s => bAnd(Nat.beq (Nat.land s (nat_lit 1)) (nat_lit 1),
    strictB (colourK n S T N.pre k) fun C =>
      allN n (fun w => bIf(Nat.beq (cget C w) col,
        Nat.beq (fld(s, Nat.add w (nat_lit 1), nat_lit 1)) (nat_lit 1), true)))))))

@[expose] noncomputable def leafK (n : Nat) (S : Nat → Nat) (T : Nat) (AC : Nat → Nat) (na : Nat)
    (Cs k D : Nat) (N : SNode) : Bool :=
  strictB (colourK n S T N.pre k) fun C =>
    bIf(Nat.beq N.out (nat_lit 1),
      bAnd(Nat.blt N.acc na, strictB (AC N.acc) fun A => allN n (fun v =>
        strictB (pg (nat_lit 12) (nat_lit 4095) A v) fun a =>
          bAnd(Nat.blt a n, Nat.beq (cget C a) (cget Cs v)))),
      bAnd(Nat.beq N.out (nat_lit 2), strictB (wd D (nat_lit 1)) fun v =>
        bAnd(Nat.blt v n, strictB (cget Cs v) fun sv =>
          allN n (fun w => Bool.not (Nat.beq (cget C w) sv)))))

@[expose] noncomputable def nodeK (n : Nat) (S : Nat → Nat) (T : Nat) (PL : Nat → Nat) (np : Nat)
    (AC : Nat → Nat) (na : Nat) (nodes : Array SNode) (base SC : List Nat) (CB k : Nat)
    (DT : Nat → Nat) (i : Nat) : Bool :=
  bIf(Nat.blt (lenL (nodes[i]!).pre) (lenL base),
    branchK n S T PL np nodes k (getL SC (lenL (nodes[i]!).pre)) (DT i) (nodes[i]!),
    leafK n S T AC na CB k (DT i) (nodes[i]!))

@[expose] noncomputable def srcColK (n : Nat) (S : Nat → Nat) (T : Nat) (base : List Nat)
    (k d sc : Nat) : Bool :=
  Nat.beq (cget (colourK n S T (base.take d) k) (base.getD d (nat_lit 0))) sc

@[expose] noncomputable def preCorrK (n : Nat) (pre : List Nat) : Nat → List Nat → Nat :=
  List.rec (motive := fun _ => Nat → List Nat → Nat) (fun _ _ => nat_lit 0)
    (fun a _ ih off E => Nat.add
      (nIf(bAnd(Nat.blt a n, Bool.not (memL E a)),
        Nat.shiftLeft (Nat.mul (nat_lit 2) (Nat.add off (nat_lit 1)))
          (Nat.add (nat_lit 64) (Nat.mul (nat_lit 32) a)), nat_lit 0))
      (ih (Nat.add off (nat_lit 1)) (a :: E))) pre

@[expose] noncomputable def colourKr (n : Nat) (S : Nat → Nat) (T F : Nat) (pre : List Nat)
    (k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (Nat.add F (preCorrK n pre (nat_lit 0) []))
    (fun _ C => strictN C fun C => stepKc n S T C) k

@[expose] noncomputable def branchKc (n : Nat) (S : Nat → Nat) (T F : Nat) (PL : Nat → Nat)
    (np : Nat) (nodes : Array SNode) (k col D : Nat) (N : SNode) : Bool :=
  bAnd(Nat.beq N.out (nat_lit 0),
  bAnd(allL N.pool (fun j => Nat.blt j np),
  bAnd(allL N.pool (fun j => allL N.pre (fun x => Nat.beq (pg (nat_lit 12) (nat_lit 4095) (PL j) x) x)),
  bAnd(kidsOK nodes N,
  strictB (recMask n PL N D) fun s => bAnd(Nat.beq (Nat.land s (nat_lit 1)) (nat_lit 1),
    strictB (colourKr n S T F N.pre k) fun C =>
      allN n (fun w => bIf(Nat.beq (cget C w) col,
        Nat.beq (fld(s, Nat.add w (nat_lit 1), nat_lit 1)) (nat_lit 1), true)))))))

@[expose] noncomputable def leafKc (n : Nat) (S : Nat → Nat) (T F : Nat) (AC : Nat → Nat) (na : Nat)
    (Cs k D : Nat) (N : SNode) : Bool :=
  strictB (colourKr n S T F N.pre k) fun C =>
    bIf(Nat.beq N.out (nat_lit 1),
      bAnd(Nat.blt N.acc na, strictB (AC N.acc) fun A => allN n (fun v =>
        strictB (pg (nat_lit 12) (nat_lit 4095) A v) fun a =>
          bAnd(Nat.blt a n, Nat.beq (cget C a) (cget Cs v)))),
      bAnd(Nat.beq N.out (nat_lit 2), strictB (wd D (nat_lit 1)) fun v =>
        bAnd(Nat.blt v n, strictB (cget Cs v) fun sv =>
          allN n (fun w => Bool.not (Nat.beq (cget C w) sv)))))

@[expose] noncomputable def nodeKc (n : Nat) (S : Nat → Nat) (T F : Nat) (PL : Nat → Nat) (np : Nat)
    (AC : Nat → Nat) (na : Nat) (nodes : Array SNode) (base SC : List Nat) (CB k : Nat)
    (DT : Nat → Nat) (i : Nat) : Bool :=
  bIf(Nat.blt (lenL (nodes[i]!).pre) (lenL base),
    branchKc n S T F PL np nodes k (getL SC (lenL (nodes[i]!).pre)) (DT i) (nodes[i]!),
    leafKc n S T F AC na CB k (DT i) (nodes[i]!))

@[expose] noncomputable def srcColKc (n : Nat) (S : Nat → Nat) (T F : Nat) (base : List Nat)
    (k d sc : Nat) : Bool :=
  Nat.beq (cget (colourKr n S T F (base.take d) k) (base.getD d (nat_lit 0))) sc

end CFSG.KC.S2071

end

namespace CFSG.KC.S2071

public theorem memL_iffC (E : List Nat) (a : Nat) : memL E a = true ↔ a ∈ E := by
  induction E with
  | nil => exact ⟨fun h => Bool.noConfusion h, fun h => absurd h List.not_mem_nil⟩
  | cons b E ih =>
    change bIf(Nat.beq b a, true, memL E a) = true ↔ _
    rw [List.mem_cons]
    cases h : Nat.beq b a
    · change memL E a = true ↔ _
      have hb : a ≠ b := fun e => Nat.ne_of_beq_eq_false h e.symm
      rw [ih]
      exact ⟨Or.inr, fun h' => h'.resolve_left hb⟩
    · exact ⟨fun _ => Or.inl (Nat.eq_of_beq_eq_true h).symm, fun _ => rfl⟩

end CFSG.KC.S2071
