module

public import Init.Data.Bool

namespace CFSG.KC.EnumSound

public theorem _root_.CFSG.KS.MaxD2.bnot_e {c : Bool} (h : Bool.rec (motive := fun _ => Bool) true false c = true) :
    c = false := by
  cases c
  · rfl
  · exact absurd h Bool.false_ne_true

end CFSG.KC.EnumSound

namespace CFSG.KC.Trace6091

public theorem toNat_xor (a b : Bool) : (a ^^ b).toNat = a.toNat ^^^ b.toNat := by
  cases a <;> cases b <;> rfl

end CFSG.KC.Trace6091
