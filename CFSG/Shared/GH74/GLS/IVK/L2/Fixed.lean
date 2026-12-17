module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Basic.Finite.Defs
import CFSG.GH74.GLS.IVK.L2.Fixed
import Mathlib.RingTheory.SimpleRing.Principal

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.GH74.GLS.IVK
open scoped commutatorElement

public theorem l3bf_mem_zpowers_of_fixes {F : Type} [Field F] [Finite F] (σ τ : F ≃+* F)
    (hτ : ∀ t : F, σ t = t → τ t = t) : τ ∈ Subgroup.zpowers σ := by
  classical
  have hG : IsGaloisGroup (Subgroup.zpowers σ) (fixedField σ) F :=
    IsGaloisGroup.fixedPoints (Subgroup.zpowers σ) F
  let τ' : F ≃ₐ[fixedField σ] F := AlgEquiv.ofCommutes (e := τ) (fun x => by
    exact hτ x ((mem_fixedField_iff σ x).mp x.2))
  obtain ⟨h, hh⟩ :=
    (IsGaloisGroup.mulEquivAlgEquiv (Subgroup.zpowers σ) (fixedField σ) F).surjective τ'
  have hτh : (h : F ≃+* F) = τ := by
    ext x
    have := congrArg (fun a : F ≃ₐ[fixedField σ] F => a x) hh
    exact this
  rw [← hτh]
  exact h.2

end CFSG.HardMathSupport.Solomon.Coordinator
