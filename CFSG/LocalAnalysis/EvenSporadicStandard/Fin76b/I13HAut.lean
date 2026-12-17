module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Fin76b.E69Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Aesop.Frontend
public import Aesop.Frontend.Basic
public import Mathlib.Init
public import Mathlib.Tactic.Bound.Init

public section

namespace CFSG.EvenSporadicStandard.Fin76b.E613

open AutETable E69

section Group

variable {Γ : Type*} [Group Γ]

instance innAut_normal : ((MulAut.conj : Γ →* MulAut Γ).range).Normal where
  conj_mem := by
    rintro _ ⟨h, rfl⟩ g
    refine ⟨g h, MulEquiv.ext fun x => ?_⟩
    simp [MulAut.conj_apply]

end Group

end CFSG.EvenSporadicStandard.Fin76b.E613
