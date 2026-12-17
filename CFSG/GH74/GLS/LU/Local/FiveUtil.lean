module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.GH74.GLS.IVK.Lifted.QuatAut
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Pointwise

public section

open Subgroup CFSG
open scoped commutatorElement

namespace CFSG.GH74.GLS.LU.Local.Five

variable {G : Type} [Group G]

theorem commutator_mul_mul_of_commute {b b' l l' : G} (hbl : Commute b l) (hbb' : Commute b b')
    (hbl' : Commute b l') (hb'l : Commute b' l) (hb'l' : Commute b' l') :
    ⁅b * l, b' * l'⁆ = ⁅l, l'⁆ := by
  simp only [commutatorElement_def]
  have hw : Commute b (l * b' * l' * l⁻¹) :=
    (((hbl.mul_right hbb'.symm.symm)).mul_right hbl').mul_right hbl.inv_right
  have h1 : b * (l * b' * l' * l⁻¹) * b⁻¹ = l * b' * l' * l⁻¹ := hw.mul_inv_cancel
  have hQ : Commute b' (l * l' * l⁻¹ * l'⁻¹) :=
    ((hb'l.mul_right hb'l').mul_right hb'l.inv_right).mul_right hb'l'.inv_right
  have h2 : b' * (l * l' * l⁻¹ * l'⁻¹) * b'⁻¹ = l * l' * l⁻¹ * l'⁻¹ := hQ.mul_inv_cancel
  calc b * l * (b' * l') * (b * l)⁻¹ * (b' * l')⁻¹
      = (b * (l * b' * l' * l⁻¹) * b⁻¹) * l'⁻¹ * b'⁻¹ := by group
    _ = (l * b' * l' * l⁻¹) * l'⁻¹ * b'⁻¹ := by rw [h1]
    _ = (l * b') * l' * l⁻¹ * l'⁻¹ * b'⁻¹ := by group
    _ = (b' * l) * l' * l⁻¹ * l'⁻¹ * b'⁻¹ := by rw [← hb'l.eq]
    _ = b' * (l * l' * l⁻¹ * l'⁻¹) * b'⁻¹ := by group
    _ = l * l' * l⁻¹ * l'⁻¹ := h2

theorem perfect_le_complement {E L' M B : Subgroup G} {c : G}
    (hnorm : ∀ l ∈ L', ∀ e ∈ E, l * e * l⁻¹ ∈ E) (hdisj : ∀ x ∈ E, x ∈ L' → x = 1)
    (hM : M ≤ E ⊔ L') (hMp : ⁅M, M⁆ = M) (hc : c ∈ L') (hMc : ∀ m ∈ M, m * c = c * m)
    (hB : ∀ e ∈ E, c * e * c⁻¹ = e → e ∈ B) (hBab : ∀ b ∈ B, ∀ b' ∈ B, b * b' = b' * b)
    (hBM : ∀ b ∈ B, ∀ m ∈ M, b * m = m * b) : M ≤ L' := by
  have hdec : ∀ m ∈ M, ∃ b ∈ B, ∃ l ∈ L', m = b * l := by
    intro m hm
    obtain ⟨e, he, l, hl, rfl⟩ := mem_sup_of_normalizes hnorm (hM hm)
    refine ⟨e, hB e he ?_, l, hl, rfl⟩
    have he' : c * e * c⁻¹ ∈ E := hnorm c hc e he
    have hl' : c * l * c⁻¹ ∈ L' := L'.mul_mem (L'.mul_mem hc hl) (L'.inv_mem hc)
    have h1 : (c * e * c⁻¹) * (c * l * c⁻¹) = e * l := by
      have := hMc (e * l) hm
      calc (c * e * c⁻¹) * (c * l * c⁻¹) = c * (e * l) * c⁻¹ := by group
        _ = (e * l * c) * c⁻¹ := by rw [← this]
        _ = e * l := by group
    have h2 : e⁻¹ * (c * e * c⁻¹) = l * (c * l * c⁻¹)⁻¹ := by
      have : c * e * c⁻¹ = e * l * (c * l * c⁻¹)⁻¹ := by
        rw [← h1]; group
      rw [this]; group
    have hx1 : e⁻¹ * (c * e * c⁻¹) ∈ E := E.mul_mem (E.inv_mem he) he'
    have hx2 : e⁻¹ * (c * e * c⁻¹) ∈ L' := by
      rw [h2]; exact L'.mul_mem hl (L'.inv_mem hl')
    have hx := hdisj _ hx1 hx2
    have h3 : e * (e⁻¹ * (c * e * c⁻¹)) = e * 1 := by rw [hx]
    simpa using h3
  have hcomm : ∀ m ∈ M, ∀ m' ∈ M, ⁅m, m'⁆ ∈ L' := by
    intro m hm m' hm'
    obtain ⟨b, hb, l, hl, rfl⟩ := hdec m hm
    obtain ⟨b', hb', l', hl', rfl⟩ := hdec m' hm'
    have hbb' : Commute b b' := hBab b hb b' hb'
    have hbm : Commute b (b * l) := hBM b hb _ hm
    have hbl : Commute b l := by simpa using (Commute.refl b).inv_right.mul_right hbm
    have hbm' : Commute b (b' * l') := hBM b hb _ hm'
    have hbl' : Commute b l' := by simpa using hbb'.inv_right.mul_right hbm'
    have hb'm : Commute b' (b * l) := hBM b' hb' _ hm
    have hb'l : Commute b' l := by simpa using hbb'.symm.inv_right.mul_right hb'm
    have hb'm' : Commute b' (b' * l') := hBM b' hb' _ hm'
    have hb'l' : Commute b' l' := by simpa using (Commute.refl b').inv_right.mul_right hb'm'
    rw [commutator_mul_mul_of_commute hbl hbb' hbl' hb'l hb'l']
    simp only [commutatorElement_def]
    exact L'.mul_mem (L'.mul_mem (L'.mul_mem hl hl') (L'.inv_mem hl)) (L'.inv_mem hl')
  have := Subgroup.commutator_le.mpr hcomm
  rwa [hMp] at this

end CFSG.GH74.GLS.LU.Local.Five
