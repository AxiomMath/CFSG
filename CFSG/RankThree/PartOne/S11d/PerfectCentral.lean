module

public import CFSG.RankThree.PartOne.KC.UnitaryCrossPrimeGroup
import CFSG.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.RankThree.PartOne

open Subgroup


theorem commute_of_commutator_central {Γ : Type*} [Group Γ] {Q : Subgroup Γ}
    (hQ : Group.IsPerfect ↥Q) {G : Γ} (h : ∀ q ∈ Q, G * q * G⁻¹ * q⁻¹ ∈ Subgroup.center Γ) :
    ∀ q ∈ Q, G * q = q * G := by
  have h1 := hom_eq_of_perfect hQ ((MulAut.conj G).toMonoidHom.comp Q.subtype) Q.subtype
    (fun q => h q q.2)
  intro q hq
  have := congrArg (fun f : ↥Q →* Γ => f ⟨q, hq⟩) h1
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Subgroup.coe_subtype] at this
  calc G * q = G * q * G⁻¹ * G := by group
    _ = q * G := by rw [this]

end CFSG.RankThree.PartOne
