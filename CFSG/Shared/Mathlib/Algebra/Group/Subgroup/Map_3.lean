module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map

namespace CFSG.Semidihedral.Principal.CoprimeFixedPoint
universe u v
variable {A : Type u} {G : Type v} [Group A] [Group G]

public theorem map_eq (α : A →* MulAut G) (N : Subgroup G) (hN : ∀ a : A, ∀ n ∈ N, α a n ∈ N)
    (a : A) : N.map ((α a : G ≃* G) : G →* G) = N := by
  apply le_antisymm
  · rintro _ ⟨n, hn, rfl⟩
    exact hN a n hn
  · intro n hn
    refine ⟨α a⁻¹ n, hN a⁻¹ n hn, ?_⟩
    change α a (α a⁻¹ n) = n
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

end CFSG.Semidihedral.Principal.CoprimeFixedPoint
