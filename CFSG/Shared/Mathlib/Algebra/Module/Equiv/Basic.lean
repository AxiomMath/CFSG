module

public import Mathlib.Algebra.Module.Equiv.Basic

namespace CFSG.RankThree.PartOne.KCOrthogonal
open Module
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {x : V ≃ₗ[K] V}

public theorem toLinearMap_pow (x : V ≃ₗ[K] V) (n : ℕ) : (x ^ n).toLinearMap = x.toLinearMap ^ n :=
  map_pow (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := K) (M := V)) x n

end CFSG.RankThree.PartOne.KCOrthogonal
