module

public import CFSG.LinearAlgebra.LinearGroups.Generation
public import CFSG.Adapters.SpecialLinearPerfect
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

public section

namespace CFSG.LinearGroups

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

theorem special_linear_dimension_two_perfect (hK : ∃ s : Finset K, s.card = 4) :
    Group.IsPerfect (SpecialLinearGroup (Fin 2) K) := by
  obtain ⟨l, hl⟩ := field_scalar_with_nontrivial_square hK
  refine ⟨SL2.commutator_eq_top l.ne_zero ?_⟩
  intro h
  apply hl
  apply Units.ext
  simpa using h

theorem special_linear_isPerfect (hn : 2 ≤ n) (h : 3 ≤ n ∨ ∃ s : Finset K, s.card = 4) :
    Group.IsPerfect (SpecialLinearGroup (Fin n) K) := by
  rcases h with h3 | h4
  · exact ClassicalModels.specialLinear_isPerfect_of_three_le h3
  · rcases Nat.lt_or_ge n 3 with hlt | h3
    · obtain rfl : n = 2 := by omega
      exact special_linear_dimension_two_perfect h4
    · exact ClassicalModels.specialLinear_isPerfect_of_three_le h3

theorem linear_projective_perfect (hn : 2 ≤ n) (h : 3 ≤ n ∨ ∃ s : Finset K, s.card = 4) :
    Group.IsPerfect (ProjectiveSpecialLinearGroup (Fin n) K) := by
  have := special_linear_isPerfect hn h
  infer_instance

theorem linear_projective_nontrivial (hn : 2 ≤ n) :
    Nontrivial (ProjectiveSpecialLinearGroup (Fin n) K) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  infer_instance

end CFSG.LinearGroups

end

namespace CFSG.StandardType

public lemma psuC2dD_SL_isPerfect {k : ℕ} {F : Type} [Field F] [Finite F]
    (hk : 2 ≤ k) (hbig : 4 ≤ Nat.card F) :
    Group.IsPerfect (Matrix.SpecialLinearGroup (Fin k) F) := by
  refine CFSG.LinearGroups.special_linear_isPerfect hk ?_
  by_cases hk3 : 3 ≤ k
  · exact Or.inl hk3
  · right
    have : Fintype F := Fintype.ofFinite F
    have h4 : 4 ≤ (Finset.univ : Finset F).card := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact hbig
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := Finset.univ) h4
    exact ⟨s, hs⟩

end CFSG.StandardType

namespace CFSG.StandardType.TablePThreeKG

public theorem uniNCComp_isPerfectSL (m : ℕ) (E : Type) [Field E] (hm : 2 ≤ m)
    (hmE : m = 2 → 4 ≤ Nat.card E) :
    Group.IsPerfect (Matrix.SpecialLinearGroup (Fin m) E) := by
  rcases lt_or_eq_of_le hm with h3 | h2
  · exact CFSG.LinearGroups.special_linear_isPerfect (by omega) (Or.inl (by omega))
  · subst m
    have hcard : 4 ≤ Nat.card E := hmE rfl
    have : Finite E := Nat.finite_of_card_ne_zero (by omega)
    let : Fintype E := Fintype.ofFinite E
    have h4 : ∃ s : Finset E, s.card = 4 := by
      have h : 4 ≤ (Finset.univ : Finset E).card := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact hcard
      obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq h
      exact ⟨t, ht⟩
    exact CFSG.LinearGroups.special_linear_isPerfect le_rfl (Or.inr h4)

end CFSG.StandardType.TablePThreeKG

namespace CFSG.Quasithin.Vol2.KGNat
open Matrix
variable {K : Type} [Field K]

public theorem commutator_SL2_eq_top [Finite K] (h4 : 4 ≤ Nat.card K) :
    commutator (Matrix.SpecialLinearGroup (Fin 2) K) = ⊤ := by
  have := Fintype.ofFinite K
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset K)) (n := 4)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; omega)
  exact (CFSG.LinearGroups.special_linear_dimension_two_perfect ⟨s, hs⟩).commutator_eq_top

end CFSG.Quasithin.Vol2.KGNat
