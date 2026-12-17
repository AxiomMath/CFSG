module

public import CFSG.SignalizerFunctorTheorem.McBride.Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.SignalizerFunctorTheorem.McBride.Prelim.Semisimple

namespace CFSG.SignalizerFunctorTheorem.McBride.Near.Lemma213
open scoped Pointwise
variable {Γ : Type*} [Group Γ] {G : Subgroup Γ}

public theorem kOf_ne_bot [Finite Γ] {G : Subgroup Γ} (hsol : sol G = ⊥) (hG : G ≠ ⊥) : kOf G ≠ ⊥ := by
  intro hK
  apply hG
  have h := centralizer_kOf_eq_bot hsol
  rwa [hK, centralizer_bot, inf_top_eq] at h

end CFSG.SignalizerFunctorTheorem.McBride.Near.Lemma213
