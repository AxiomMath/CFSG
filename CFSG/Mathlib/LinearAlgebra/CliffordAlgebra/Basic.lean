module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.CliffordAlgebra.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.CliffordAlgebra.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

lemma bmsdm_map_commute_iota_of_polar_eq_zero
    {R M₁ M₂ : Type} [CommRing R] [CharP R 2]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    (f : Q₁ →qᵢ Q₂) (m' : M₂)
    (hpol : ∀ v : M₁, QuadraticMap.polar (⇑Q₂) (f v) m' = 0) (a : CliffordAlgebra Q₁) :
    Commute ((CliffordAlgebra.map f) a) (CliffordAlgebra.ι Q₂ m') := by
  have hneg : ∀ b : CliffordAlgebra Q₂, -b = b := by
    intro b
    have h1 : (-1 : R) = 1 := CharTwo.neg_eq (1 : R)
    calc -b = (-1 : R) • b := (neg_one_smul R b).symm
      _ = (1 : R) • b := by rw [h1]
      _ = b := one_smul _ _
  have hx : a ∈ Algebra.adjoin R (Set.range (CliffordAlgebra.ι Q₁)) := by
    rw [CliffordAlgebra.adjoin_range_ι]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      rw [CliffordAlgebra.map_apply_ι f v]
      have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := Q₂) (f v) m'
      rw [hpol v, map_zero] at h
      have h' : (CliffordAlgebra.ι Q₂) (f v) * (CliffordAlgebra.ι Q₂) m' =
          (CliffordAlgebra.ι Q₂) m' * (CliffordAlgebra.ι Q₂) (f v) := by
        have h2 := add_eq_zero_iff_eq_neg.mp h
        rwa [hneg] at h2
      exact h'
  | algebraMap r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r _
  | add x y hx hy ihx ihy =>
      rw [map_add]
      exact ihx.add_left ihy
  | mul x y hx hy ihx ihy =>
      rw [map_mul]
      exact ihx.mul_left ihy

end CFSG
