module

public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.ExteriorPower.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.ExteriorPower.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

section

open Matrix exteriorPower
variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem u6_iotaMulti_ne_zero_of_li {v : Fin 3 → Fin 6 → F} (h : LinearIndependent F v) :
    exteriorPower.ιMulti F 3 v ≠ 0 := by
  have hinj : LinearMap.ker (Fintype.linearCombination F v) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (LinearIndependent.fintypeLinearCombination_injective h)
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination F v) hinj
  have hφv : ∀ j, φ (v j) = Pi.single j 1 := by
    intro j
    have := LinearMap.congr_fun hφ (Pi.single j 1)
    simpa [Fintype.linearCombination_apply_single] using this
  let Λ : (Fin 6 → F) [⋀^Fin 3]→ₗ[F] F :=
    (Matrix.detRowAlternating : (Fin 3 → F) [⋀^Fin 3]→ₗ[F] F).compLinearMap φ
  intro h0
  have h1 : (exteriorPower.alternatingMapLinearEquiv Λ) (exteriorPower.ιMulti F 3 v) = Λ v :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti Λ v
  rw [h0, map_zero] at h1
  have h2 : Λ v = 1 := by
    show Matrix.det (Matrix.of fun j => φ (v j)) = 1
    have : (Matrix.of fun j => φ (v j)) = (1 : Matrix (Fin 3) (Fin 3) F) := by
      ext j i
      rw [Matrix.of_apply, hφv j, Pi.single_apply, Matrix.one_apply]
      simp [eq_comm]
    rw [this, Matrix.det_one]
  rw [h2] at h1
  exact one_ne_zero h1.symm

end

end CFSG
