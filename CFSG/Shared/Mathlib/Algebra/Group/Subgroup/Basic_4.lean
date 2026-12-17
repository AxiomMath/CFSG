module

public import CFSG.Quasithin.Background.A1cModuleDefs
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped Pointwise
variable {W : Type} [CommGroup W]

public lemma s16c13bc_isIrr_map {L : Subgroup (MulAut W)} {σ : MulAut W}
    (hσ : σ ∈ Subgroup.normalizer (L : Set (MulAut W))) {J : Subgroup W}
    (hJ : XMod.IsIrr ↥L J) : XMod.IsIrr ↥L (J.map σ.toMonoidHom) := by
  obtain ⟨hinv, hlt, hirr⟩ := hJ
  have hmem : ∀ a ∈ L, σ⁻¹ * a * σ ∈ L :=
    fun a ha => (Subgroup.mem_normalizer_iff''.1 hσ a).1 ha
  refine ⟨?_, ?_, ?_⟩
  · intro a u hu
    obtain ⟨j, hj, rfl⟩ := hu
    exact ⟨((⟨σ⁻¹ * a * σ, hmem a a.2⟩ : ↥L) • j), hinv _ j hj, by
      show σ ((σ⁻¹ * (a : MulAut W) * σ) j) = (a : MulAut W) (σ j)
      simp [MulAut.mul_apply]⟩
  · refine bot_lt_iff_ne_bot.mpr fun hb => hlt.ne' ?_
    rw [eq_bot_iff]
    intro x hx
    have hx' : σ x ∈ J.map σ.toMonoidHom := ⟨x, hx, rfl⟩
    rw [hb, Subgroup.mem_bot] at hx'
    rw [Subgroup.mem_bot]
    exact σ.injective (by simpa using hx')
  · intro J' hJ'inv _ hJ'le
    have hle : J'.map σ⁻¹.toMonoidHom ≤ J := by
      intro y hy
      obtain ⟨j', hj', rfl⟩ := hy
      obtain ⟨j, hj, hjj⟩ := hJ'le hj'
      have h2 : σ⁻¹ j' = j := by
        rw [← hjj]
        exact σ.symm_apply_apply j
      show σ⁻¹ j' ∈ J
      rw [h2]
      exact hj
    have hinv' : XMod.IsInv ↥L (J'.map σ⁻¹.toMonoidHom) := by
      intro a y hy
      obtain ⟨j', hj', rfl⟩ := hy
      refine ⟨(σ * (a : MulAut W) * σ⁻¹) j',
        hJ'inv ⟨σ * (a : MulAut W) * σ⁻¹, (Subgroup.mem_normalizer_iff.1 hσ a).1 a.2⟩ j' hj', ?_⟩
      show σ⁻¹ ((σ * (a : MulAut W) * σ⁻¹) j') = (a : MulAut W) (σ⁻¹ j')
      simp [MulAut.mul_apply]
    rcases hirr _ hinv' bot_le hle with h1 | h1
    · left
      rw [← map_inv_map σ J', h1, Subgroup.map_bot]
    · right
      rw [← map_inv_map σ J', h1]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
