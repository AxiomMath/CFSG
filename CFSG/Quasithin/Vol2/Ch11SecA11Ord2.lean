module

public import CFSG.Quasithin.Background.A3Structure312Defs

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecA

open CFSG.Blueprint

theorem card_M22_dvd : Nat.card ↥NativeSporadic.M22 ∣ Nat.factorial 22 := by
  have := Subgroup.card_subgroup_dvd_card NativeSporadic.M22
  rwa [Nat.card_perm, Nat.card_fin] at this

theorem twentythree_dvd_card_M24 : 23 ∣ Nat.card ↥NativeSporadic.M24 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  obtain ⟨g, hg, hg23, hg1⟩ : ∃ g ∈ NativeSporadic.M24, g ^ 23 = 1 ∧ g ≠ 1 := by
    refine ⟨_, Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
      (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))), ?_, ?_⟩
    · decide +kernel
    · decide +kernel
  have ho : orderOf (⟨g, hg⟩ : ↥NativeSporadic.M24) = 23 := by
    rw [Subgroup.orderOf_mk]
    exact orderOf_eq_prime hg23 hg1
  rw [← ho]
  exact orderOf_dvd_natCard _

theorem card_M24_dvd : Nat.card ↥NativeSporadic.M24 ∣ Nat.factorial 24 := by
  have := Subgroup.card_subgroup_dvd_card NativeSporadic.M24
  rwa [Nat.card_perm, Nat.card_fin] at this

variable {X : Type} [Group X]

theorem card_of_isExt [Finite X] {PV PY : ∀ (V : Type) [Group V], Prop} (h : IsExt X PV PY)
    (hPV : ∀ (V : Type) [Group V] [Finite V], PV V → ∃ k, Nat.card V = 2 ^ k) :
    ∃ (V : Subgroup X) (_ : V.Normal), PY (X ⧸ V) ∧ ∃ k, Nat.card X = 2 ^ k * Nat.card (X ⧸ V) := by
  obtain ⟨V, hV, hPV', hPY⟩ := h
  obtain ⟨k, hk⟩ := hPV _ hPV'
  refine ⟨V, hV, hPY, k, ?_⟩
  rw [V.card_eq_card_quotient_mul_card_subgroup, hk, mul_comm]

theorem card_isExtraspecial2 {m : ℕ} (h : IsExtraspecial2 m X) : Nat.card X = 2 ^ (1 + 2 * m) :=
  h.2

end CFSG.Quasithin.Vol2.Ch11.SecA

end

namespace CFSG.Quasithin.H13.KG12614

public theorem card_e2 (n : ℕ) : ∀ (V : Type) [Group V] [Finite V], IsE2 n V → ∃ m, Nat.card V = 2 ^ m :=
  fun _ _ _ h => ⟨n, Ch4.L4314Row.card_isE2 h⟩

end CFSG.Quasithin.H13.KG12614
