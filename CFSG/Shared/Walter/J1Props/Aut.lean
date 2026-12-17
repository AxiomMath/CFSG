module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.Walter.J1Props.Aut
import CFSG.Walter.Models

namespace CFSG.Quasithin.H13
open CFSG.Walter
open CFSG.Walter.J1Props
open CFSG.Open
open CFSG.Blueprint
variable {Q : Type} [Group Q]

public theorem exists_eq_conj_of_j1
    (e : Q ≃* NativeSporadic.Carrier .J1) (ξ : MulAut Q) : ∃ g : Q, ξ = MulAut.conj g := by
  let ε : Q ≃* walterJ1 := e.trans walterJ1EquivNative.symm
  obtain ⟨g, hg⟩ := J3_aut (ε.symm.trans (ξ.trans ε))
  refine ⟨ε.symm g, MulEquiv.ext fun x => ε.injective ?_⟩
  have h1 := congrArg (fun f : MulAut walterJ1 => f (ε x)) hg
  simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulAut.conj_apply] at h1
  rw [h1]
  simp

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13.NQCore
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)
open scoped commutatorElement

public theorem outer_comm_of_j1 {X : Type} [Group X]
    (e : X ≃* CFSG.Blueprint.NativeSporadic.Carrier .J1) : ∀ a b : Outer X, a * b = b * a := by
  intro a b
  have hone : ∀ c : Outer X, c = 1 := by
    intro c
    obtain ⟨ξ, rfl⟩ := QuotientGroup.mk_surjective c
    let ε : X ≃* CFSG.Open.walterJ1 := e.trans CFSG.Walter.walterJ1EquivNative.symm
    obtain ⟨g, hg⟩ := CFSG.Walter.J1Props.J3_aut (ε.symm.trans (ξ.trans ε))
    have hξ : ξ = MulAut.conj (ε.symm g) := by
      apply MulEquiv.ext
      intro x
      apply ε.injective
      have h1 := congrArg (fun f : MulAut CFSG.Open.walterJ1 => f (ε x)) hg
      simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MulAut.conj_apply] at h1
      rw [h1]
      simp
    rw [QuotientGroup.eq_one_iff]
    exact ⟨ε.symm g, hξ.symm⟩
  rw [hone a, hone b]

end CFSG.Quasithin.H13.NQCore
