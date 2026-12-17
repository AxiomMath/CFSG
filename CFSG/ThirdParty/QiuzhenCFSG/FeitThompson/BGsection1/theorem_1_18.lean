module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.theorem_1_17

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

public section

/-
**Kind**: Theorem
**Note**: Theorem 1.18
**Stmt**:
Let $G$ be a finite group.
Let $p$ be a prime.
Let $S$ be a Sylow $p$-subgroup of $G$.
Let $S \subset Z(N_G(S))$.
Then $G$ has a normal $p$-complement.
-/

public theorem CFSG.hasNormalPComplement_of_sylow_le_center_normalizer
    {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G)
    (hS : (S : Subgroup G) ≤ centerIn (G := G) (Subgroup.normalizer (S : Subgroup G))) :
    HasNormalPComplement p G := by
  simpa [HasNormalPComplement] using
    (exists_normal_coprime_subgroup_and_pgroup_quotient_of_sylow_le_center_normalizer
      (G := G) p S hS)


end

namespace CFSG.HardMathSupport.Dickson.SuzukiReeB

public theorem hasNormalPComplement_two_of_cyclic {C : Type} [Group C] [Finite C]
    (hcyc : ∀ S : Sylow 2 C, IsCyclic S) : CFSG.HasNormalPComplement 2 C := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h2 : 2 ∣ Nat.card C
  · let S : Sylow 2 C := Classical.choice Sylow.nonempty
    have hmin : (Nat.card C).minFac = 2 := (Nat.minFac_eq_two_iff (Nat.card C)).2 h2
    have hNC : Subgroup.normalizer (S : Set C) ≤ Subgroup.centralizer (S : Set C) :=
      (hcyc S).normalizer_le_centralizer hmin
    have hScenter : (S : Subgroup C) ≤
        CFSG.centerIn (G := C) (Subgroup.normalizer (S : Subgroup C)) := by
      intro s hs
      refine ⟨Subgroup.le_normalizer hs, ?_⟩
      change s ∈ Subgroup.centralizer (Subgroup.normalizer (S : Set C) : Set C)
      rw [Subgroup.mem_centralizer_iff]
      intro g hg
      exact (Subgroup.mem_centralizer_iff.mp (hNC hg) s hs).symm
    exact CFSG.hasNormalPComplement_of_sylow_le_center_normalizer 2 S hScenter
  · have hodd : Odd (Nat.card C) := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      exact h2
    refine ⟨⊤, inferInstance, ?_, ?_⟩
    · simpa using hodd.coprime_two_left
    · intro x
      refine ⟨0, ?_⟩
      have hsub : Subsingleton (C ⧸ (⊤ : Subgroup C)) := QuotientGroup.subsingleton_quotient_top
      simpa using (@Subsingleton.elim _ hsub x 1)

end CFSG.HardMathSupport.Dickson.SuzukiReeB
