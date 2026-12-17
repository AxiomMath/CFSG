module

public import CFSG.LocalAnalysis.RankThreeEvenClassification.PrimeNormalizerStep
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.PGroup_6

public section

open scoped commutatorElement

namespace CFSG.RankThreeEvenClassification.Helpers

universe u

theorem pGroup_coatom_quotient_commutative {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (hpgroup : IsPGroup prime G)
    (subgroup : Subgroup G) (hmaximal : IsCoatom subgroup) [subgroup.Normal] :
    IsMulCommutative (G ⧸ subgroup) := by
  have : Fact prime.Prime := ⟨hprime⟩
  have hcard : Nat.card (G ⧸ subgroup) = prime := by
    rw [← Subgroup.index_eq_card]
    exact SignalizerFunctor.Helpers.pgroup_maximal_subgroup_index prime hprime hpgroup subgroup hmaximal
  have : IsCyclic (G ⧸ subgroup) := isCyclic_of_prime_card hcard
  infer_instance

theorem pGroup_pow_mem_frattini {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (hpgroup : IsPGroup prime G) (member : G) :
    member ^ prime ∈ frattini G := by
  change member ^ prime ∈ ⨅ (subgroup : Subgroup G) (_ : IsCoatom subgroup), subgroup
  apply Subgroup.mem_iInf.mpr
  intro subgroup
  apply Subgroup.mem_iInf.mpr
  intro hmaximal
  have : subgroup.Normal := pGroup_coatom_normal prime hprime hpgroup subgroup hmaximal
  have hcard : Nat.card (G ⧸ subgroup) = prime := by
    rw [← Subgroup.index_eq_card]
    exact SignalizerFunctor.Helpers.pgroup_maximal_subgroup_index prime hprime hpgroup subgroup hmaximal
  have hmem : member ^ prime ∈ (QuotientGroup.mk' subgroup).ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_pow, ← hcard]
    exact pow_card_eq_one'
  rwa [QuotientGroup.ker_mk'] at hmem

theorem pGroup_commutator_le_frattini {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (hpgroup : IsPGroup prime G) :
    ⁅(⊤ : Subgroup G), ⊤⁆ ≤ frattini G := by
  change ⁅(⊤ : Subgroup G), ⊤⁆ ≤ ⨅ (subgroup : Subgroup G) (_ : IsCoatom subgroup), subgroup
  apply le_iInf
  intro subgroup
  apply le_iInf
  intro hmaximal
  have : subgroup.Normal := pGroup_coatom_normal prime hprime hpgroup subgroup hmaximal
  have hcommutative := pGroup_coatom_quotient_commutative prime hprime hpgroup subgroup hmaximal
  apply Subgroup.commutator_le.mpr
  intro first _ second _
  have hmem : ⁅first, second⁆ ∈ (QuotientGroup.mk' subgroup).ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_commutatorElement]
    have hcommute : Commute (QuotientGroup.mk' subgroup first) (QuotientGroup.mk' subgroup second) :=
      isMulCommutative_iff.mp hcommutative _ _
    exact hcommute.commutator_eq
  rwa [QuotientGroup.ker_mk'] at hmem

theorem pGroup_frattini_quotient_commutative {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (hpgroup : IsPGroup prime G) :
    IsMulCommutative (G ⧸ frattini G) := by
  apply isMulCommutative_iff.mpr
  intro first second
  obtain ⟨first, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) first
  obtain ⟨second, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) second
  have hmem : ⁅first, second⁆ ∈ frattini G :=
    pGroup_commutator_le_frattini prime hprime hpgroup
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top first) (Subgroup.mem_top second))
  have heq : QuotientGroup.mk' (frattini G) ⁅first, second⁆ = 1 := by
    apply MonoidHom.mem_ker.mp
    rwa [QuotientGroup.ker_mk']
  rw [map_commutatorElement] at heq
  exact commutatorElement_eq_one_iff_mul_comm.mp heq

theorem pGroup_frattini_quotient_pow_eq_one {G : Type u} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (hpgroup : IsPGroup prime G)
    (member : G ⧸ frattini G) : member ^ prime = 1 := by
  obtain ⟨member, rfl⟩ := QuotientGroup.mk'_surjective (frattini G) member
  rw [← map_pow]
  apply MonoidHom.mem_ker.mp
  rw [QuotientGroup.ker_mk']
  exact pGroup_pow_mem_frattini prime hprime hpgroup member

end CFSG.RankThreeEvenClassification.Helpers
