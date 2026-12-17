module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
import CFSG.GroupTheory.ABGLocalTools.Constraint
import CFSG.Walter.Ree.Model.JTHyp

namespace CFSG.HardMathSupport.Dickson.SuzukiReeB
open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement

public theorem isSolvable_of_three_not_dvd_of_sylow_two_small {C : Type} [Group C] [Finite C]
    (h3 : ¬ 3 ∣ Nat.card C)
    (hT : ∀ T : Sylow 2 C, Nat.card T ≤ 4 ∧
      ∀ a ∈ (T : Subgroup C), ∀ b ∈ (T : Subgroup C), a * b = b * a ∧ a * a = 1) :
    Group.IsSolvable C := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨T₀⟩ : Nonempty (Sylow 2 C) := inferInstance
  have hcard : ∀ T : Sylow 2 C, Nat.card T = Nat.card T₀ := fun T =>
    Nat.card_congr (Sylow.equiv T T₀).toEquiv
  have hpow : ∀ T : Sylow 2 C, Nat.card T = 2 ^ (Nat.card C).factorization 2 := fun T =>
    T.card_eq_multiplicity
  by_cases h4 : Nat.card T₀ = 4
  · have hD : CFSG.GorensteinWalter.HasDihedralSylowTwo C := by
      intro T
      refine ⟨1, le_refl 1, ?_⟩
      have hT4 : Nat.card T = 4 := (hcard T).trans h4
      have hK : IsKleinFour ↥(T : Subgroup C) := by
        refine ⟨hT4, ?_⟩
        have : Nontrivial ↥(T : Subgroup C) := by
          rw [← Finite.one_lt_card_iff_nontrivial]
          rw [hT4]
          norm_num
        rw [Monoid.exponent_eq_prime_iff Nat.prime_two]
        intro g hg
        apply orderOf_eq_prime
        · have h' : g * g = 1 := Subtype.ext ((hT T).2 g.1 g.2 g.1 g.2).2
          simpa [sq] using h'
        · exact hg
      have e := (IsKleinFour.nonempty_mulEquiv (G₁ := ↥(T : Subgroup C))
        (G₂ := DihedralGroup 2)).some
      exact ⟨by simpa using e⟩
    exact isSolvable_of_odd_normal_two_quotient (CFSG.pPrimeCore 2 C) CFSG.pPrimeCore_coprime_card
      (LieComp.isPGroup_two_quotient_of_dihedral h3 hD)
  · have hcycT : ∀ T : Sylow 2 C, IsCyclic T := by
      intro T
      have h4' : Nat.card T ≠ 4 := by rw [hcard T]; exact h4
      have hk : (Nat.card C).factorization 2 ≤ 1 := by
        by_contra hlt
        push Not at hlt
        have : 2 ^ 2 ≤ 2 ^ (Nat.card C).factorization 2 := Nat.pow_le_pow_right (by norm_num) hlt
        have := (hT T).1
        have := hpow T
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h0 | h1
      · have : Nat.card T = 1 := by rw [hpow T, h0]; rfl
        have : Subsingleton T := (Nat.card_eq_one_iff_unique.mp this).1
        infer_instance
      · have : Nat.card T = 2 := by rw [hpow T, h1]; rfl
        exact isCyclic_of_prime_card this
    obtain ⟨N, hNn, hNc, hNq⟩ := hasNormalPComplement_two_of_cyclic hcycT
    have := hNn
    exact isSolvable_of_odd_normal_two_quotient N hNc hNq

end CFSG.HardMathSupport.Dickson.SuzukiReeB
