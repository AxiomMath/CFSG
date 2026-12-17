module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Certificates.Kernel.Orders.Cert
import CFSG.Mathlib.Data.Char

namespace CFSG.KS.Ord
open CFSG.KC.Ord

public theorem ws_eq (c : Char) :
    ws c.toNat = CFSG.Blueprint.NativeSporadic.asciiWhitespace c := by
  unfold ws CFSG.Blueprint.NativeSporadic.asciiWhitespace
  rw [beq_char, beq_char, beq_char, beq_char]
  have e1 : (' ' : Char).toNat = 32 := rfl
  have e2 : ('\t' : Char).toNat = 9 := rfl
  have e3 : ('\n' : Char).toNat = 10 := rfl
  have e4 : ('\r' : Char).toNat = 13 := rfl
  rw [e1, e2, e3, e4]
  generalize c.toNat = x
  unfold andB
  apply Bool.eq_iff_iff.mpr
  by_cases h9 : 9 ≤ x ∧ x ≤ 13
  · have h2 : Nat.ble 9 x = true := Nat.ble_eq.mpr h9.1
    have h3 : Nat.ble x 13 = true := Nat.ble_eq.mpr h9.2
    rw [h2, h3]
    simp only [true_iff, Bool.or_eq_true, beq_iff_eq]
    omega
  · have hb : Bool.rec (motive := fun _ => Bool) false (Nat.ble x 13) (Nat.ble 9 x) = false := by
      cases h2 : Nat.ble 9 x
      · rfl
      · cases h3 : Nat.ble x 13
        · rfl
        · exact absurd ⟨Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩ h9
    rw [hb]
    change Nat.beq x 32 = true ↔ _
    simp only [Nat.beq_eq, Bool.or_eq_true, beq_iff_eq]
    omega

end CFSG.KS.Ord
