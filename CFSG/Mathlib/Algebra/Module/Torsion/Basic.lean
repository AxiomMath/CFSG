module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Algebra.Module.Torsion.Basic`

Lemmas about notions from `Mathlib.Algebra.Module.Torsion.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_fixed_vector_of_isPGroup {K V : Type*} [Field K] [Finite K] [CharP K 2]
    [AddCommGroup V] [Module K V] [Finite V] (Λ : Subgroup (V ≃ₗ[K] V)) (hΛ : IsPGroup 2 Λ)
    (S : Submodule K V) (hS : ∀ T ∈ Λ, ∀ v ∈ S, T v ∈ S) (hS0 : S ≠ ⊥) :
    ∃ v ∈ S, v ≠ 0 ∧ ∀ T ∈ Λ, T v = v := by
  let : MulAction Λ S :=
    { smul := fun T v => ⟨T.1 v.1, hS T.1 T.2 v.1 v.2⟩
      one_smul := fun v => Subtype.ext rfl
      mul_smul := fun a b v => Subtype.ext rfl }
  have h2S : 2 ∣ Nat.card S := by
    have : Module.Finite K S := Module.Finite.of_finite
    rw [Module.natCard_eq_pow_finrank (K := K) (V := S)]
    have hK : 2 ∣ Nat.card K := by
      have := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card]
      exact (CharP.cast_eq_zero_iff K 2 _).mp (Nat.cast_card_eq_zero K)
    exact dvd_pow hK (by rwa [Ne, Submodule.finrank_eq_zero])
  obtain ⟨v, hv, hv0⟩ := hΛ.exists_fixed_point_of_prime_dvd_card_of_fixed_point S h2S
    (a := 0) (MulAction.mem_fixedPoints.mpr fun T => Subtype.ext (map_zero T.1))
  refine ⟨v.1, v.2, fun h => hv0 (Subtype.ext h.symm), fun T hT => ?_⟩
  exact congrArg Subtype.val (MulAction.mem_fixedPoints.mp hv ⟨T, hT⟩)

end CFSG
