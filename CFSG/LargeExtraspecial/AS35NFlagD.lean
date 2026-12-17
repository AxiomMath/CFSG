module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.LargeExtraspecial.AS35KRbar
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherEvenOrthogonalRealization
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.LargeExtraspecial.AS35N

open Subgroup Matrix CFSG.Open CFSG.ClassicalGroups.Unitary CFSG.LieType.Universal.Unitary
  CFSG.Fischer.Classification CFSG.Fischer.Classification.Unitary
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
  CFSG.LargeExtraspecial.AS35K
open CFSG.Blueprint.Fischer (K)

variable {m : ℕ}

theorem omega_sq_add : ω * ω + ω + 1 = 0 := by
  have h1 := frob_omega
  rw [frob_apply, sq] at h1
  rw [h1, add_assoc, add_self_K]

theorem ringEquiv_cases (φ : K ≃+* K) : (∀ c, φ c = c) ∨ φ ω = frob ω := by
  have hφ2 : φ ω * φ ω + φ ω + 1 = 0 := by
    rw [← map_mul, ← map_add, ← map_one φ, ← map_add, omega_sq_add, map_zero]
  have hcases : φ ω = ω ∨ φ ω = ω + 1 := by
    rcases K_cases' (φ ω) with h | h | h | h
    · exfalso
      rw [h] at hφ2
      simp at hφ2
    · exfalso
      rw [h, one_mul, add_self_K, zero_add] at hφ2
      exact one_ne_zero hφ2
    · exact Or.inl h
    · exact Or.inr h
  rcases hcases with h | h
  · left
    intro c
    rcases K_cases' c with rfl | rfl | rfl | rfl
    · exact map_zero φ
    · exact map_one φ
    · exact h
    · rw [map_add, map_one, h]
  · right
    rw [h, frob_omega]

end CFSG.LargeExtraspecial.AS35N
