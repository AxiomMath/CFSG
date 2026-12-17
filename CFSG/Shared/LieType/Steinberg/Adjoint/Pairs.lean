module

public import CFSG.HardMathSupport.Timmesfeld.LangTorus.RigidRank
public import CFSG.LieType.Steinberg.Adjoint.Pairs

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped MatrixGroups commutatorElement
set_option linter.unusedSectionVars false
variable {τ : Tag}

public theorem outer_iform_self_of_simplyLaced (hsl : SimplyLacedTag τ) {γ : Fin τ.rank → ℤ}
    (hγ : IsRoot τ γ) : iform γ γ = 2 := by
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hγ
  rcases hsl with rfl | rfl | rfl | rfl <;> simpa [Tag.symmetrizer] using hj

end CFSG.HardMathSupport.Timmesfeld.LangTorus
