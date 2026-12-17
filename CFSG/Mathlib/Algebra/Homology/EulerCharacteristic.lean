module

public import Init.Core
public import Init.Data.Fin.Lemmas
public import Init.Data.Function
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Algebra.Homology.EulerCharacteristic`

Lemmas about notions from `Mathlib.Algebra.Homology.EulerCharacteristic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem triD4Line_pow_bijective (k K : Type) [Field k] [Field K] [Algebra k K] [Finite K]
    (hdeg : Module.finrank k K = 3) (σ : K ≃ₐ[k] K) (hσ : orderOf σ = 3) :
    Function.Bijective (fun i : Fin 3 => σ ^ (i : ℕ)) := by
  have : Finite k := Finite.of_injective _ (algebraMap k K).injective
  have : FiniteDimensional k K := Module.Finite.of_finite
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i j hij => Fin.ext (pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hσ]; exact i.isLt)
    (by rw [Set.mem_Iio, hσ]; exact j.isLt) hij), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdeg]

end CFSG
