module

public import Init.Prelude

namespace CFSG.KC.F4NA

public theorem _root_.CFSG.KC.B433Alt.covS_brec {x y c : Bool} (h : Bool.rec (motive := fun _ => Bool) x y c = true) :
    (c = true → y = true) ∧ (c = false → x = true) := by
  cases c
  · exact ⟨fun h' => absurd h' (by decide), fun _ => h⟩
  · exact ⟨fun _ => h, fun h' => absurd h' (by decide)⟩

end CFSG.KC.F4NA

namespace CFSG

public theorem bool_rec_eq {α : Sort _} (x y : α) (b : Bool) :
    (Bool.rec (motive := fun _ => α) x y b) = if b then y else x := by
  cases b <;> rfl

end CFSG

namespace CFSG.KC.Co2R3.Snd

public theorem ble_t {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h

end CFSG.KC.Co2R3.Snd
