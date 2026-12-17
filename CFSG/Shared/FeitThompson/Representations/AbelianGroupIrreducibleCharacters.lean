module

public import CFSG.FeitThompson.Representations.ClassFunctionInnerProductNorms
import CFSG.FeitThompson.Representations.AbelianGroupIrreducibleCharacters
import CFSG.FeitThompson.Representations.TensorAndDualCharacters
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.FeitThompson.SolvableNormalLayer
open Module
set_option autoImplicit true
set_option maxSynthPendingDepth 3

public theorem coe_monoidHom_units_mem_Irr {G : Type*} [Group G] (χ : G →* ℂˣ) :
    (fun g => (χ g : ℂ)) ∈ Irr G := by
  have hirr : (Representation.twist (Representation.trivial ℂ G ℂ) χ).IsIrreducible :=
    Representation.isIrreducible_of_finrank_eq_one _ (finrank_self ℂ)
  have h := character_mem_Irr_of_isIrreducible _ hirr
  have hc : (Representation.twist (Representation.trivial ℂ G ℂ) χ).character
      = fun g => (χ g : ℂ) := by
    funext g
    rw [Representation.character_twist]
    simp [Representation.character, Representation.trivial]
  rwa [hc] at h

end CFSG.FeitThompson.SolvableNormalLayer
