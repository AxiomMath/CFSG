module

public import CFSG.LocalAnalysis.ComponentClassification.AutL2FactsStated
public import CFSG.LocalAnalysis.ComponentClassification.GSThmB5bTypes
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public noncomputable section

namespace CFSG.ComponentClassification.AutL2Facts

open CFSG.GorensteinWalter CFSG.ComponentClassification.CatalogueSchreierLinearTwo Subgroup
open CFSG.Assembly.LowTwoRank (StatedSL StatedProj projectiveSpecialLinearGroupEquivStatedProj)

theorem card_eq_of_psl2_card_eq {F₁ F : Type} [Field F₁] [Finite F₁] [Field F] [Finite F]
    (h₁ : IsOddPrimePower (Nat.card F₁)) (h : IsOddPrimePower (Nat.card F))
    (hc : Nat.card (PSL2 F₁) = Nat.card (PSL2 F)) : Nat.card F₁ = Nat.card F := by
  rw [psl2_card_formula F₁ h₁, psl2_card_formula F h] at hc
  exact eq_of_mul_sq_sub_one_div_two_eq Finite.card_pos Finite.card_pos hc

theorem outerDiag_transport {Y : Type} [Group Y] [Finite Y] {F : Type} [Field F] [Finite F]
    (hodd : IsOddPrimePower (Nat.card F)) (e : Y ≃* PSL2 F) (σ : MulAut Y)
    (hσ : GSThmB.IsOuterDiagonalPSL2 σ) :
    (autEquiv e σ).right = 1 ∧ autEquiv e σ ∉ pGammaL2PSLRange F := by
  obtain ⟨⟨F₁, _, _, e₁, A, hA⟩, hnot⟩ := hσ
  constructor
  ·
    have hdet : ¬ IsSquare ((A : Matrix (Fin 2) (Fin 2) F₁).det) := by
      rintro ⟨μ, hμ⟩
      have hμ0 : μ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hμ
        exact A.det_ne_zero hμ
      set s : GL (Fin 2) F₁ := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 μ hμ0)⁻¹
      set B : GL (Fin 2) F₁ := s * A
      have hs : ∀ X : GL (Fin 2) F₁, s * X = X * s := by
        intro X
        have hc : s ∈ Subgroup.center (GL (Fin 2) F₁) := by
          rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
          exact ⟨_, rfl⟩
        exact (Subgroup.mem_center_iff.mp hc X).symm
      have hB : B ∈ StatedSL 2 F₁ := by
        rw [mem_statedSL_iff]
        simp only [B, s, Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_scalar,
          Matrix.det_mul, hμ, Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, ← pow_two,
          inv_mul_cancel₀ (pow_ne_zero 2 hμ0)]
      have hconj : ∀ M : StatedSL 2 F₁, A * (M : GL (Fin 2) F₁) * A⁻¹ = B * M * B⁻¹ := by
        intro M
        calc A * (M : GL (Fin 2) F₁) * A⁻¹ = s * (A * M * A⁻¹) * s⁻¹ := by
              rw [hs, mul_inv_cancel_right]
          _ = B * M * B⁻¹ := by simp only [B, mul_inv_rev, mul_assoc]
      apply hnot
      refine ⟨e₁.symm (QuotientGroup.mk ⟨B, hB⟩)⁻¹, fun y => ?_⟩
      obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (e₁ y)
      have hy : y = e₁.symm (QuotientGroup.mk M) := by rw [hM, MulEquiv.symm_apply_apply]
      have h1 := hA M ⟨_, conj_mem_statedSL A M⟩ rfl
      rw [hy]
      apply e₁.injective
      rw [h1, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
        inv_inv, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      exact hconj M
    have h2 : ringChar F₁ ≠ 2 := fun h => hdet (FiniteField.isSquare_of_char_two h _)
    have h₁ := isOddPrimePower_of_ringChar h2
    have hcard : Nat.card F₁ = Nat.card F := by
      apply card_eq_of_psl2_card_eq h₁ hodd
      rw [Nat.card_congr (projectiveSpecialLinearGroupEquivStatedProj 2 F₁).toEquiv,
        ← Nat.card_congr e₁.toEquiv, Nat.card_congr e.toEquiv]
    have : Fintype F₁ := Fintype.ofFinite F₁
    have : Fintype F := Fintype.ofFinite F
    let θ : F₁ ≃+* F := FiniteField.ringEquivOfCardEq (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard])
    set e₂ : Y ≃* PSL2 F := e₁.trans (statedEquiv θ)
    have h₂ : autEquiv e₂ σ =
        SemidirectProduct.inl (Matrix.ProjGenLinGroup.mk
          (Matrix.GeneralLinearGroup.map θ.toRingHom A)) := by
      rw [autEquiv_eq_iff, semilinearAction_inl, congr_trans_apply]
      apply congr_statedEquiv_conj θ A
      intro M N hN
      rw [MulAut.congr_apply]
      simp only [MulEquiv.trans_apply]
      exact hA M N hN
    rw [autEquiv_eq_conj e e₂, h₂]
    simp
  · intro hmem
    rw [← map_autEquiv_innAut e] at hmem
    obtain ⟨α, ⟨g, rfl⟩, hα⟩ := hmem
    have := (autEquiv e).injective hα
    apply hnot
    refine ⟨g⁻¹, fun y => ?_⟩
    rw [← this]
    simp [MulAut.conj_apply]

end CFSG.ComponentClassification.AutL2Facts
