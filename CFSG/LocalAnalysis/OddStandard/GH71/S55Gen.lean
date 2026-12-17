module

public import Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.Algebra.Group.End

public section

namespace CFSG.OddStandard.GH71.S55

variable {Y Γ : Type*} [Group Y] [Group Γ]

@[expose] def NormalizesPSub (ℓ : ℕ) (α : MulAut Y) : Prop :=
  ∃ R : Subgroup Y, R ≠ ⊥ ∧ IsPGroup ℓ R ∧ R.map α.toMonoidHom = R

@[expose] def FixesInvolution (α : MulAut Y) : Prop :=
  ∃ t : Y, orderOf t = 2 ∧ α t = t

theorem normalizesPSub_of_congr (e : Y ≃* Γ) {ℓ : ℕ} {α : MulAut Y}
    (h : NormalizesPSub ℓ (MulAut.congr e α)) : NormalizesPSub ℓ α := by
  obtain ⟨R, hR1, hRp, hRα⟩ := h
  refine ⟨R.map e.symm.toMonoidHom, fun hb => hR1 ?_, hRp.map _, ?_⟩
  · exact (Subgroup.map_eq_bot_iff_of_injective R (f := e.symm.toMonoidHom)
      e.symm.injective).1 hb
  · have hc : α.toMonoidHom.comp e.symm.toMonoidHom =
        e.symm.toMonoidHom.comp (MulAut.congr e α).toMonoidHom := by
      ext x
      change α (e.symm x) = e.symm (e (α (e.symm (x))))
      rw [e.symm_apply_apply]
    rw [Subgroup.map_map, hc, ← Subgroup.map_map, hRα]

theorem fixesInvolution_of_congr (e : Y ≃* Γ) {α : MulAut Y}
    (h : FixesInvolution (MulAut.congr e α)) : FixesInvolution α := by
  obtain ⟨t, ht2, htα⟩ := h
  refine ⟨e.symm t, by rw [MulEquiv.orderOf_eq]; exact ht2, ?_⟩
  have h1 : e (α (e.symm t)) = t := htα
  calc α (e.symm t) = e.symm (e (α (e.symm t))) := (e.symm_apply_apply _).symm
    _ = e.symm t := by rw [h1]

theorem normalizesPSub_of_conj {ℓ : ℕ} {α : MulAut Y} (γ : MulAut Y)
    (h : NormalizesPSub ℓ (γ * α * γ⁻¹)) : NormalizesPSub ℓ α :=
  normalizesPSub_of_congr γ h

theorem fixesInvolution_of_conj {α : MulAut Y} (γ : MulAut Y)
    (h : FixesInvolution (γ * α * γ⁻¹)) : FixesInvolution α :=
  fixesInvolution_of_congr γ h

end CFSG.OddStandard.GH71.S55
