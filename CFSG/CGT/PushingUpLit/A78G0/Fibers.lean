module

public import Mathlib.Data.Set.Card

public section

namespace CFSG.CGT.PushingUpLit.A78G0

theorem ncard_offDiag_eq {α : Type*} (s : Set α) (hs : s.Finite) :
    s.offDiag.ncard = s.ncard * (s.ncard - 1) := by
  classical
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  rw [← Finset.coe_offDiag, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.offDiag_card,
    Nat.mul_sub_one]

end CFSG.CGT.PushingUpLit.A78G0
