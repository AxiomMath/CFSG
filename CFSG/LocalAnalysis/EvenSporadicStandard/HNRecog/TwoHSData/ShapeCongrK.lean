module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.ShapeCongr

public section

namespace CFSG.EvenSporadicStandard.HNRecog

open Subgroup

universe u v

variable {X : Type u} {X' : Type v} [Group X] [Group X']

theorem IsShapeK.of_mulEquiv (e : X ≃* X') (h : IsShapeK X) : IsShapeK X' := by
  obtain ⟨N, hNn, hNp, hNcard, ⟨hquot⟩, ⟨hcen⟩, Q, hQplus, hQsup, hQcard⟩ := h
  have : N.Normal := hNn
  let N' : Subgroup X' := N.map e.toMonoidHom
  let φ : N ≃* N' := TwoHSData.mapMulEquiv e N
  have : N'.Normal := TwoHSData.instNormalMapMulEquiv e N
  let Q' : Subgroup N' := Q.map φ.toMonoidHom
  have hmap_center : (Subgroup.center N).map φ.toMonoidHom = Subgroup.center N' := by
    apply le_antisymm
    · exact Subgroup.map_center_le_center φ.surjective
    · rintro x hx
      obtain ⟨y, rfl⟩ := φ.surjective x
      refine Subgroup.mem_map.mpr ⟨y, ?_, rfl⟩
      rw [Subgroup.mem_center_iff] at hx ⊢
      intro z
      apply φ.injective
      rw [map_mul, map_mul]
      exact hx (φ z)
  refine ⟨N', inferInstance, hNp.of_equiv φ, (Nat.card_congr φ.toEquiv).symm.trans hNcard,
    ⟨(TwoHSData.quotMapMulEquiv e N).symm.trans hquot⟩,
    ⟨(Subgroup.centerCongr φ).symm.trans hcen⟩, Q',
    IsPlusExtraspecial.map_mulEquiv φ hQplus, ?_, ?_⟩
  · have h := congrArg (Subgroup.map φ.toMonoidHom) hQsup
    rw [Subgroup.map_sup, hmap_center,
      Subgroup.map_top_of_surjective φ.toMonoidHom φ.surjective] at h
    exact h
  · have hinf : (Subgroup.center N ⊓ Q).map φ.toMonoidHom = Subgroup.center N' ⊓ Q' := by
      rw [Subgroup.map_inf_eq (Subgroup.center N) Q φ.toMonoidHom φ.injective, hmap_center]
    rw [← hinf, Subgroup.card_map_of_injective φ.injective, hQcard]

end CFSG.EvenSporadicStandard.HNRecog
