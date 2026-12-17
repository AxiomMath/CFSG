module

public import Mathlib.GroupTheory.Index

public section

namespace CFSG.KC.Fi22Omega

theorem orbit_eq_of_card {G X : Type*} [Group G] [Finite G] [MulAction G X] (x : X) {n : ℕ}
    (f : ℕ → X) (hf : ∀ i < n, f i ∈ MulAction.orbit G x)
    (hinj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (hG : Nat.card G ≤ n * Nat.card (MulAction.stabilizer G x)) :
    MulAction.orbit G x = f '' {i | i < n} ∧ (MulAction.stabilizer G x).index = n := by
  have hfin : (MulAction.orbit G x).Finite := Set.finite_range _
  have himg : f '' {i | i < n} ⊆ MulAction.orbit G x := by
    rintro _ ⟨i, hi, rfl⟩
    exact hf i hi
  have hcard : (f '' {i | i < n}).ncard = n := by
    have hinj' : Set.InjOn f {i | i < n} := fun i hi j hj e => hinj i hi j hj e
    rw [hinj'.ncard_image]
    have e : {i : ℕ | i < n} = ↑(Finset.range n) := by
      ext i
      simp
    rw [e, Set.ncard_coe_finset, Finset.card_range]
  have hle : n ≤ (MulAction.orbit G x).ncard := hcard ▸ Set.ncard_le_ncard himg hfin
  have hidx := MulAction.index_stabilizer G x
  have hmul := (MulAction.stabilizer G x).card_mul_index
  have hpos : 0 < Nat.card (MulAction.stabilizer G x) := Nat.card_pos
  have hge : (MulAction.orbit G x).ncard ≤ n := by
    rw [← hidx]
    by_contra hlt
    have : n * Nat.card (MulAction.stabilizer G x) <
        (MulAction.stabilizer G x).index * Nat.card (MulAction.stabilizer G x) :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    rw [Nat.mul_comm (MulAction.stabilizer G x).index, hmul] at this
    omega
  have heq : (MulAction.orbit G x).ncard = n := le_antisymm hge hle
  refine ⟨(Set.eq_of_subset_of_ncard_le himg (by rw [heq, hcard]) hfin).symm, ?_⟩
  rw [hidx, heq]

end CFSG.KC.Fi22Omega

end
