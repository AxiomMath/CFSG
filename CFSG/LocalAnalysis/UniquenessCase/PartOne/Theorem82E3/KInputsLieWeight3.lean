module

public import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.KInputsLie
import CFSG.ClassicalGroups.Symplectic.Sp6ThreeLocalCoords
import CFSG.ClassicalGroups.Symplectic.Sp6ThreeLocalOrthLevi
import CFSG.GroupTheory.WeirSylow.UniqueE27Symplectic
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82.KInputs811Centre
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82.KInputs811CoordsSignedCompare
import CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82.KInputs811ModelUnpack
import CFSG.Mathlib.Algebra.CharP.Invertible

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

open CFSG.Open CFSG.LinearAlgebra CFSG.ClassicalGroups.Symplectic Subgroup
open scoped MatrixGroups

theorem k7Sp6Weight3_holds :
    K7Sp6Weight3 := by
  intro Y _ _ f hf h A _ _ c hc v hv
  have hq : 4 ≤ 2 ^ f :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
  have hZ : center Y = ⊥ := Theorem82.center_eq_bot_of_isLie811_of_ne h (by decide)
    (fun _ h2 => by rw [h2] at hq; norm_num at hq)
  obtain ⟨-, -, -, -, hm⟩ := h
  obtain ⟨K, _, _, _, hK, hK3, ⟨e⟩⟩ :=
    Theorem82.ModelUnpack.exists_model_of_lieModel_psp (by decide) hm
  have hs := isCubeRootBlock_cubeRootBlockStd
    (od_three_ne_zero_of_charP (K := K) Nat.prime_two (by decide))
  have hN : (StatedScalars (Fin 3 ⊕ Fin 3) K).subgroupOf (StatedSp 3 K) = ⊥ :=
    StatedAPI.statedScalars_subgroupOf_statedSp_eq_bot
  obtain ⟨g, hg⟩ := (Sp6ThreeLocal.c₀_signedCoords hs).exists_conj_eq_of_model _
    (by rw [hN, Subgroup.card_bot]; norm_num)
    (GroupTheory.WeirSylow.uniqueElemSylow_statedProj_statedSp_three K hK3) (center Y)
    (by rw [hZ, Subgroup.card_bot]; norm_num) e hc
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk'_surjective _ g
  have hNi : Function.Injective
      (QuotientGroup.mk' ((StatedScalars (Fin 3 ⊕ Fin 3) K).subgroupOf (StatedSp 3 K))) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hN]
  have hZi : Function.Injective (QuotientGroup.mk' (center Y)) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hZ]
  let πH : StatedSp 3 K ≃* StatedProj (StatedSp 3 K) :=
    MulEquiv.ofBijective _ ⟨hNi, QuotientGroup.mk'_surjective _⟩
  let πY : Y ≃* Y ⧸ center Y := MulEquiv.ofBijective _ ⟨hZi, QuotientGroup.mk'_surjective _⟩
  let Θ : StatedSp 3 K ≃* Y := (πH.trans e.symm).trans πY.symm
  have hΘ : ∀ x, e (QuotientGroup.mk' (center Y) (Θ x)) = QuotientGroup.mk' _ x := fun x => by
    change e (πY (πY.symm (e.symm (πH x)))) = πH x
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  have hcw : ∀ w, c w = Θ (g₀ * Sp6ThreeLocal.c₀ hs w * g₀⁻¹) := fun w => by
    apply hZi
    apply e.injective
    rw [hΘ, hg w, map_mul, map_mul, map_inv]
  obtain ⟨n, hn⟩ := hc.2.2.2 1 v hv
  have hv' : c (Multiplicative.ofAdd v) = n * c (Multiplicative.ofAdd ![1, 1, 1]) * n⁻¹ := by
    rw [hn]
    congr 2
    funext i
    fin_cases i <;> simp
  let φ : StatedSp 3 K →* Y :=
    (MulAut.conj n).toMonoidHom.comp (Θ.toMonoidHom.comp (MulAut.conj g₀).toMonoidHom)
  have hφ : Function.Injective φ :=
    (MulAut.conj n).injective.comp (Θ.injective.comp (MulAut.conj g₀).injective)
  have hcv : c (Multiplicative.ofAdd v) =
      φ (Sp6ThreeLocal.c₀ hs (Multiplicative.ofAdd ![1, 1, 1])) := by
    rw [hv', hcw]
    rfl
  let χ : SL(2, K) →* Y := φ.comp Sp6ThreeLocal.weightThreeSL
  have hχ : Function.Injective χ := hφ.comp Sp6ThreeLocal.weightThreeSL_injective
  have eK : ↥χ.range ≃* SL(2, K) := (MonoidHom.ofInjective hχ).symm
  refine ⟨χ.range, ?_, CFSG.IsQuasisimple.of_mulEquiv eK
    (weightThree_isQuasisimple_sl2 (by rw [hK]; exact hq)), ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    rw [hy, hcv]
    change φ _ * φ (Sp6ThreeLocal.weightThreeSL z) = φ (Sp6ThreeLocal.weightThreeSL z) * φ _
    rw [← map_mul, ← map_mul, (Sp6ThreeLocal.commute_c₀_point_111_weightThreeSL hs z).eq]
  · have hcen : Nat.card (center ↥χ.range) = 1 := by
      rw [Nat.card_congr (Subgroup.centerCongr eK).toEquiv, center_SL2_eq_bot',
        Subgroup.card_bot]
    have hcard := Subgroup.card_eq_card_quotient_mul_card_subgroup (center ↥χ.range)
    rw [hcen, mul_one, Nat.card_congr eK.toEquiv] at hcard
    rw [← hcard, ← hs.orderOf_eq_three]
    exact orderOf_dvd_natCard _

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3
