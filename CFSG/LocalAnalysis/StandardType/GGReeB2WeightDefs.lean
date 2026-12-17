module

public import CFSG.LocalAnalysis.StandardType.GGReeB2CondCDefs

public section

namespace CFSG.StandardType.ReeB2Fixed

@[expose] def wtSet (m : ℕ) (J : Finset (Fin (2 * m + 1))) : Set (ZMod (2 ^ (2 * m + 1) - 1)) :=
  {x | ∃ y ∈ Lam (2 * m + 1) J, x = (1 + 2 ^ m) * y}

@[expose] def hw (m : ℕ) (J : Finset (Fin (2 * m + 1))) : ZMod (2 ^ (2 * m + 1) - 1) :=
  (1 + 2 ^ m) * S (2 * m + 1) J

@[expose] def OnLines {α : Type*} [Ring α] (x y : α) : Prop := x = 0 ∨ y = 0 ∨ x = y ∨ x = -y

@[expose] def sa (m : ℕ) (x : ZMod (2 ^ (2 * m + 1) - 1) × ZMod (2 ^ (2 * m + 1) - 1)) :
    ZMod (2 ^ (2 * m + 1) - 1) × ZMod (2 ^ (2 * m + 1) - 1) :=
  (2 ^ m * (x.2 - x.1), 2 ^ m * (x.1 + x.2))

@[expose] def CondH (m : ℕ) : Prop :=
  ∀ I J : Finset (Fin (2 * m + 1)), Admissible (2 * m + 1) I J →
    ∃ κ ∈ wtSet m I, ∀ I' J' : Finset (Fin (2 * m + 1)),
      (hw m I', hw m J') = sa m (κ, hw m J) → ¬ Admissible (2 * m + 1) I' J'

end CFSG.StandardType.ReeB2Fixed

end

namespace CFSG.StandardType.ReeB2Fixed

public theorem two_pow_e_eq_one (m : ℕ) :
    (2 : ZMod (2 ^ (2*m+1) - 1)) ^ (2*m+1) = 1 := by
  set N : ℕ := 2 ^ (2*m+1) - 1
  have hN : ((N : ℕ) : ZMod N) = 0 := ZMod.natCast_self N
  have hone : 1 ≤ 2 ^ (2*m+1) := Nat.one_le_two_pow
  have hsub : (2 ^ (2*m+1) - 1) + 1 = 2 ^ (2*m+1) := Nat.sub_add_cancel hone
  have h : ((2 ^ (2*m+1) : ℕ) : ZMod N) = 1 := by
    conv_lhs => rw [← hsub]
    rw [Nat.cast_add, Nat.cast_one, hN, zero_add]
  simpa [N, Nat.cast_pow] using h

end CFSG.StandardType.ReeB2Fixed
