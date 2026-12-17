module

public import CFSG.Foundations.Basic
public import CFSG.Open.Defs
import CFSG.Assembly.Subnormal
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open CFSG.Open
open Subgroup

public theorem g211_isComponentOf_top_of_isComponent {J0 : Type} [Group J0] {K : Subgroup J0}
    (hK : CFSG.IsComponent K) : IsComponentOf K ⊤ :=
  ⟨le_top, IsSubnormal.of_mathlib hK.2,
    hK.1.1.commutator_eq_top, hK.1.2.1⟩

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.CGT.Foote82.BranchAAux
open CFSG.Open
open scoped commutatorElement
variable {Γ : Type*} [Group Γ] [Finite Γ]

omit [Finite Γ] in
public theorem isComponentOf_conj {Q H : Subgroup Γ} (hQ : IsComponentOf Q H) {g : Γ} (hg : g ∈ H) :
    IsComponentOf (Q.map (MulAut.conj g).toMonoidHom) H := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_conj_self_of_mem hg]
    exact Subgroup.map_mono hQ.1
  · have := hQ.2.1.map (MulAut.conj g).toMonoidHom
    rwa [map_conj_self_of_mem hg] at this
  · exact CFSG.Open.IsQuasisimple.of_mulEquiv
      (Q.equivMapOfInjective _ (MulAut.conj g).injective).symm hQ.2.2

end CFSG.CGT.Foote82.BranchAAux
