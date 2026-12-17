module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic

namespace CFSG.HardMathSupport.Solomon.Coordinator.LBID4
open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

public theorem polar_self_eq (x : V) : polar Q x x = 2 * Q x := by
  rw [QuadraticMap.polar_self, two_nsmul, two_mul]

end CFSG.HardMathSupport.Solomon.Coordinator.LBID4

namespace CFSG
open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

public theorem onPolar_self [CharP K 2] (x : V) : polar Q x x = 0 := by
  rw [QuadraticMap.polar_self, two_nsmul, CharTwo.add_self_eq_zero]

end CFSG

namespace CFSG.ClassicalGroups.Orthogonal
open QuadraticMap
variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V)

public theorem map_smul_eq_sq (c : K) (x : V) : Q (c • x) = c ^ 2 * Q x := by
  rw [QuadraticMap.map_smul, smul_eq_mul, pow_two]

end CFSG.ClassicalGroups.Orthogonal

namespace CFSG

open QuadraticMap in
public theorem nondegenerate_polarBilin {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] {Qf : QuadraticForm K V} (hnd : ∀ x : V, (∀ y, polar Qf x y = 0) → x = 0) :
    (polarBilin Qf).Nondegenerate :=
  ⟨fun x hx => hnd x fun y => hx y, fun y hy => hnd y fun x => by rw [polar_comm]; exact hy x⟩

end CFSG

namespace CFSG.StandardType.QuadChar2
open QuadraticMap
variable {F : Type*} {E : Type*} [Field F] [CharP F 2] [AddCommGroup E] [Module F E] [FiniteDimensional F E] {Q : QuadraticForm F E}

omit [CharP F 2] [FiniteDimensional F E] in
public lemma polar_map {g : E ≃ₗ[F] E} (hg : ∀ x, Q (g x) = Q x) (x y : E) :
    polar Q (g x) (g y) = polar Q x y := by
  have h1 : Q (g x + g y) = Q (g x) + Q (g y) + polar Q (g x) (g y) := by
    rw [QuadraticMap.map_add Q]
  have h2 : Q (g x + g y) = Q x + Q y + polar Q x y := by
    rw [← map_add g x y, hg, QuadraticMap.map_add Q]
  rw [h1, hg x, hg y] at h2
  exact add_left_cancel h2

end CFSG.StandardType.QuadChar2
