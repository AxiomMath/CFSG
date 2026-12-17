module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.Mathlib.GroupTheory.Subgroup.Center

namespace CFSG.GH74.Generic.S45
open CFSG
open Subgroup
open CFSG.ComponentClassification.OuterAutomorphisms (inner)
variable {S : Type} [Group S]

public theorem centralizer_inner_bot (hZ : Subgroup.center S = ⊥) :
    Subgroup.centralizer ((inner S : Subgroup (MulAut S)) : Set (MulAut S)) = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Subgroup.mem_centralizer_iff] at hφ
  rw [Subgroup.mem_bot]
  ext v
  have h1 : MulAut.conj (φ v) = MulAut.conj v := by
    ext w
    have h2 := congrArg (fun ψ : MulAut S => ψ (φ.symm w)) (hφ (MulAut.conj v) ⟨v, rfl⟩)
    simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv,
      MulEquiv.apply_symm_apply] at h2
    simpa [MulAut.conj_apply] using h2.symm
  simpa using conj_inj_of_center_bot hZ h1

end CFSG.GH74.Generic.S45
