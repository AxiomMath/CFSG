module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J4StrongFinal
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

public noncomputable section

namespace CFSG.AGLEmbeddingD2.Wilson.NormalizerAction

open CFSG.Sporadic.J4 CFSG.Sporadic.J4Schreier

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent


theorem TI_Q11 (g : J) (hg : g ∉ Subgroup.normalizer (Q11 : Set J)) :
    (Q11 : Subgroup J) ⊓ Q11.map (MulAut.conj g).toMonoidHom = ⊥ := by
  rw [eq_bot_iff]
  rintro w ⟨hwQ, hwQ'⟩
  rw [Subgroup.mem_bot]
  by_contra hw1
  have hcard : Nat.card (Q11.map (MulAut.conj g).toMonoidHom) = 11 ^ 3 := by
    rw [@card_map_conj J (Subgroup.toGroup J) Q11 g, card_Q11]
  by_cases hwz : w ∈ Subgroup.zpowers qz
  ·
    have hy := (@ffTorus_mem_map_conj_iff J (Subgroup.toGroup J) Q11 g w).1 hwQ'
    by_cases hyz : g⁻¹ * w * g ∈ Subgroup.zpowers qz
    · have hy1 : g⁻¹ * w * g ≠ 1 := by
        intro h1
        apply hw1
        have : w = g * (g⁻¹ * w * g) * g⁻¹ := by group
        rw [this, h1]; group
      have h1 := @zpowers_eq_of_mem_of_ne_one J (Subgroup.toGroup J) _ _ _ orderOf_qz hyz hy1
      have h2 := @zpowers_eq_of_mem_of_ne_one J (Subgroup.toGroup J) _ _ _ orderOf_qz hwz hw1
      apply hg
      have hnorm : g⁻¹ ∈ Subgroup.normalizer ((Subgroup.zpowers qz : Subgroup J) : Set J) := by
        rw [Subgroup.mem_normalizer_iff]
        intro x
        have e : g⁻¹ * x * g⁻¹⁻¹ = g⁻¹ * x * g := by group
        rw [e]
        have := @mem_zpowers_conj_iff J (Subgroup.toGroup J) g (g⁻¹ * w * g) x
        rw [show g * (g⁻¹ * w * g) * g⁻¹ = w by group] at this
        rwa [h2, h1] at this
      have := inv_mem hnorm
      rw [inv_inv] at this
      rw [← normalizer_zpowers_qz_eq_J4]
      exact this
    · have h12 := fixDim_of_mem_Q11 card_centralizer_qx_le hy hyz
      have h2 := fixDim_of_mem_zpowers_qz hwz hw1
      have := fixDim_conj g (g⁻¹ * w * g)
      rw [show g * (g⁻¹ * w * g) * g⁻¹ = w by group] at this
      omega
  · have hQ'Q := eq_Q11_of_mem card_centralizer_qx_le _ hcard hwQ hwz hwQ'
    exact hg (@mem_normalizer_of_map_conj J (Subgroup.toGroup J) Q11 g hQ'Q)

end CFSG.AGLEmbeddingD2.Wilson.NormalizerAction
