module

public import CFSG.Blueprint.SourceClassicalTransport
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.LocalAnalysis.WeakClosure81.SevenKSymplectic
public import CFSG.LocalAnalysis.WeakClosure81.SevenKUnitary
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Quasithin CFSG.Open
open Subgroup

theorem out_transport {Y Y' : Type} [Group Y] [Group Y'] (e : Y ≃* Y')
    (h : ∀ E : Subgroup (MulAut Y'), IsElemAbelian 2 E →
      E ⊓ (MulAut.conj : Y' →* MulAut Y').range = ⊥ → Nat.card E ≤ 2) :
    ∀ E : Subgroup (MulAut Y), IsElemAbelian 2 E →
      E ⊓ (MulAut.conj : Y →* MulAut Y).range = ⊥ → Nat.card E ≤ 2 := by
  intro E hE hinn
  let φ : MulAut Y ≃* MulAut Y' := MulAut.congr e
  let E' : Subgroup (MulAut Y') := E.map φ.toMonoidHom
  have hcongr_conj : ∀ y : Y, φ (MulAut.conj y) = MulAut.conj (e y) := by
    intro y
    ext z
    simp [φ, MulAut.congr_apply, MulAut.conj_apply]
  have hE' : IsElemAbelian 2 E' := hE.map φ.toMonoidHom
  have hcard : Nat.card E' = Nat.card E := Subgroup.card_map_of_injective φ.injective
  have hinn' : E' ⊓ (MulAut.conj : Y' →* MulAut Y').range = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro α ⟨hαE, hαI⟩
    obtain ⟨β, hβE, hβ⟩ := Subgroup.mem_map.mp hαE
    obtain ⟨y', hy'⟩ := hαI
    have hβmem : β ∈ E ⊓ (MulAut.conj : Y →* MulAut Y).range := by
      refine ⟨hβE, ⟨e.symm y', ?_⟩⟩
      apply φ.injective
      rw [show φ β = α from hβ, ← hy', hcongr_conj (e.symm y'), e.apply_symm_apply]
    have hβ1 : β = 1 := (Subgroup.eq_bot_iff_forall _).mp hinn β hβmem
    rw [← hβ, hβ1, map_one]
  have hle := h E' hE' hinn'
  exact hcard ▸ hle

end CFSG.LocalAnalysis.WeakClosure81
