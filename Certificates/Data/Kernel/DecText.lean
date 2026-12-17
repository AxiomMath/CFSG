module

public import Certificates.Data.Kernel.Spor.Text

public section

namespace CFSG.KC.DecText

@[expose] noncomputable def digitsOK (cs : List Char) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun ch _ ih => (Nat.beq (Char.toNat ch) 32 || (Nat.ble 48 (Char.toNat ch) &&
      Nat.ble (Char.toNat ch) 57)) && ih) cs

@[expose] noncomputable def natsRun (cs : List Char) : Nat → Bool → List Nat :=
  List.rec (motive := fun _ => Nat → Bool → List Nat)
    (fun cur st => Bool.rec (motive := fun _ => List Nat) [] [cur] st)
    (fun ch _ ih cur st =>
      Bool.rec (motive := fun _ => List Nat)
        (ih (Nat.add (Nat.mul cur 10) (Nat.sub (Char.toNat ch) 48)) true)
        (Bool.rec (motive := fun _ => List Nat) (ih 0 false) (List.cons cur (ih 0 false)) st)
        (Nat.beq (Char.toNat ch) 32))
    cs

@[expose] noncomputable def natsK (cs : List Char) : List Nat := natsRun cs 0 false

end CFSG.KC.DecText

end

namespace CFSG.KC.I22F.Pf
open CFSG.KC.DecText

public theorem dRun_nil (cur : Nat) (st : Bool) : natsRun [] cur st = if st then [cur] else [] := by
  cases st <;> rfl

end CFSG.KC.I22F.Pf

namespace CFSG.KC.I22F.Pf
open CFSG.KC.DecText

public theorem dDigits_cons (ch : Char) (cs : List Char) :
    digitsOK (ch :: cs) = ((Nat.beq ch.toNat 32 || (Nat.ble 48 ch.toNat && Nat.ble ch.toNat 57)) &&
      digitsOK cs) := rfl

end CFSG.KC.I22F.Pf

namespace CFSG.KC.I22F.Pf
open CFSG.KC.DecText

public theorem dRun_cons (ch : Char) (cs : List Char) (cur : Nat) (st : Bool) :
    natsRun (ch :: cs) cur st = if Nat.beq ch.toNat 32 = true then
      (if st then cur :: natsRun cs 0 false else natsRun cs 0 false)
      else natsRun cs (cur * 10 + (ch.toNat - 48)) true := by
  have e : natsRun (ch :: cs) cur st = Bool.rec (motive := fun _ => List Nat)
      (natsRun cs (Nat.add (Nat.mul cur 10) (Nat.sub ch.toNat 48)) true)
      (Bool.rec (motive := fun _ => List Nat) (natsRun cs 0 false)
        (List.cons cur (natsRun cs 0 false)) st) (Nat.beq ch.toNat 32) := rfl
  rw [e]
  generalize Nat.beq ch.toNat 32 = b
  cases b <;> cases st <;> rfl

end CFSG.KC.I22F.Pf
