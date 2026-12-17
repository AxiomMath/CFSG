module

public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.RepresentationTheory.Subrepresentation

/-!
# Supplementary lemmas for `Mathlib.RepresentationTheory.Subrepresentation`

Lemmas about notions from `Mathlib.RepresentationTheory.Subrepresentation` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem square_zero_of_quotientRepresentation
    {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (M : Subrepresentation ρ) (g : G)
    (hSq : (ρ g - 1) ^ 2 = 0) :
    ((Representation.quotient ρ M.toSubmodule M.apply_mem_toSubmodule) g - 1) ^ 2 = 0 := by
  let τ : Representation F G (V ⧸ M.toSubmodule) :=
    Representation.quotient ρ M.toSubmodule M.apply_mem_toSubmodule
  have hle :
      M.toSubmodule ≤ M.toSubmodule.comap (ρ g - 1) := by
    intro v hv
    change ρ g v - v ∈ M.toSubmodule
    exact M.toSubmodule.sub_mem (M.apply_mem_toSubmodule g hv) hv
  have hminus :
      τ g - 1 = M.toSubmodule.mapQ M.toSubmodule (ρ g - 1) hle := by
    ext v
    simp [τ, Representation.quotient_apply, LinearMap.sub_apply]
  rw [hminus, ← Submodule.mapQ_pow (p := M.toSubmodule) (f := ρ g - 1) (h := hle) (k := 2)]
  simp [hSq]

theorem square_zero_of_subrepresentation
    {F G V : Type*} [Field F] [Group G] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (W : Subrepresentation ρ) (g : G)
    (hSq : (ρ g - 1) ^ 2 = 0) :
    ((W.toRepresentation : Representation F G W.toSubmodule) g - 1) ^ 2 = 0 := by
  ext v
  have hv := congrArg (fun T : Module.End F V => T (v : V)) hSq
  simpa [Subrepresentation.toRepresentation, LinearMap.sub_apply,
    Module.End.mul_eq_comp, pow_two] using hv

end CFSG
