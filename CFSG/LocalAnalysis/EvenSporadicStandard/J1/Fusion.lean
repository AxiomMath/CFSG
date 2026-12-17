module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.LocalAnalysis.EvenSporadicStandard.Common.Fusion
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.EvenSporadicStandard.J1Std

open Subgroup

variable {G : Type} [Group G] [Finite G]

theorem not_two_dvd_index_of_invariant {S : Subgroup G} (hS : IsPGroup 2 S) {z : G}
    (hmax : ∀ P : Subgroup G, IsPGroup 2 P → P ≤ centralizer ({z} : Set G) →
      centralizer ({z} : Set G) ⊓ S ≤ P → P ≤ S)
    (hinv : ∀ n ∈ normalizer (S : Set G), ∃ s ∈ S, n * z * n⁻¹ = s * z * s⁻¹) :
    ¬ 2 ∣ S.index := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h2
  obtain ⟨T, hST⟩ := hS.exists_le_sylow
  have hne : S ≠ (T : Subgroup G) := fun heq => T.not_dvd_index (heq ▸ h2)
  obtain ⟨τ, hτT, hτN, hτS⟩ : ∃ τ ∈ (T : Subgroup G), τ ∈ normalizer (S : Set G) ∧ τ ∉ S := by
    by_contra hcon
    push Not at hcon
    exact hne (eq_of_normalizer_le T.isPGroup hST hcon)
  obtain ⟨s, hs, hsτ⟩ := hinv τ hτN
  have huC : s⁻¹ * τ ∈ centralizer ({z} : Set G) := by
    rw [mem_centralizer_singleton_iff]
    calc s⁻¹ * τ * z = s⁻¹ * (τ * z * τ⁻¹) * τ := by group
      _ = s⁻¹ * (s * z * s⁻¹) * τ := by rw [hsτ]
      _ = z * (s⁻¹ * τ) := by group
  have huT : s⁻¹ * τ ∈ (T : Subgroup G) := mul_mem (inv_mem (hST hs)) hτT
  have hP : IsPGroup 2 (centralizer ({z} : Set G) ⊓ (T : Subgroup G) : Subgroup G) :=
    T.isPGroup.to_inf_right
  have huS := hmax _ hP inf_le_left (inf_le_inf_left _ hST) ⟨huC, huT⟩
  apply hτS
  have h3 : τ = s * (s⁻¹ * τ) := by group
  rw [h3]
  exact mul_mem hs huS

theorem two_dvd_index_of_avoid [IsSimpleGroup G] (hnonab : ∃ a b : G, a * b ≠ b * a)
    {S U : Subgroup G} (hS : IsPGroup 2 S) (hUS : U ≤ S) (hU : U.relIndex S = 2) {z : G}
    (hzS : z ∈ S) (hzU : z ∉ U) (hz2 : orderOf z = 2) (havoid : ∀ g : G, g⁻¹ * z * g ∉ U) :
    2 ∣ S.index := by
  by_contra h
  obtain ⟨g, hg⟩ := CFSG.EvenSporadicStandard.exists_conj_mem_complement hnonab hS h hUS hU hzS
    hzU hz2
  exact havoid g hg

end CFSG.EvenSporadicStandard.J1Std
