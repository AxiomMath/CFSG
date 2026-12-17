module

public import CFSG.LocalAnalysis.StandardType.GGInnerDiagBridgeInner
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Assembly.GL83LieDefs

public section

namespace CFSG.StandardType

open CFSG.Assembly

theorem innSet_subset_matConjImage {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [Field K] (H : Subgroup (GL ι K)) (S : Set (GL ι K))
    (hS : ∀ h ∈ H, h ∈ S) :
    LargeEvenInnSet (LargeEvenProj H) ⊆ LargeEvenMatConjImage (LargeEvenProjMk H) S := by
  rintro _ ⟨r, rfl⟩
  obtain ⟨h₀, rfl⟩ := QuotientGroup.mk_surjective r
  refine ⟨(h₀ : GL ι K), hS _ h₀.2, fun h h' hh' => ?_⟩
  show (h₀ : LargeEvenProj H) * (h : LargeEvenProj H) * (h₀ : LargeEvenProj H)⁻¹ =
    (h' : LargeEvenProj H)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
  congr 1
  exact Subtype.ext (by rw [hh']; rfl)

private theorem recipeG2Derived_inn {Q : LargeEvenRawCont}
    (h : LargeEvenRecipeChevalley LargeEvenCartanG2 2 true Q) :
    LargeEvenRecipeChevalley LargeEvenCartanG2 2 true
      fun R _ I F => Q R I F ∧ LargeEvenInnSet R ⊆ I :=
  recipeChevalley_inn h

public theorem recipeTwF4_inn {a : ℕ} {Q : LargeEvenRawCont}
    (h : LargeEvenRecipeTwF4 a Q) :
    LargeEvenRecipeTwF4 a fun R _ I F => Q R I F ∧ LargeEvenInnSet R ⊆ I := by
  obtain ⟨K, _, _, hK, hQ⟩ := h
  exact ⟨K, inferInstance, inferInstance, hK, hQ, innSet_subset_chevID _⟩

theorem largeEvenRawDatum_inn_all {lab : LargeEvenLabel} {Q : LargeEvenRawCont}
    (h : LargeEvenRawDatum lab Q) :
    LargeEvenRawDatum lab fun R _ I F => Q R I F ∧ LargeEvenInnSet R ⊆ I := by
  obtain ⟨tg, l, n⟩ := lab
  cases tg with
  | A => exact LocalAnalysis.GLTheoremA.lemma119_recipeLinear_inn h
  | twA => exact LocalAnalysis.GLTheoremA.lemma119_recipeUnitary_inn h
  | B => exact LocalAnalysis.GLTheoremA.lemma119_recipeSymplectic_inn h
  | C => exact LocalAnalysis.GLTheoremA.lemma119_recipeSymplectic_inn h
  | B2der => exact LocalAnalysis.GLTheoremA.lemma119_recipeSymplecticDer_inn h
  | D =>
    by_cases hl : l = 3
    · have h' : LargeEvenRecipeLinear 4 (2 ^ n) Q := by
        simpa only [LargeEvenRawDatum, ite_eq_left hl] using h
      show (if l = 3 then _ else _)
      rw [ite_eq_left hl]
      exact LocalAnalysis.GLTheoremA.lemma119_recipeLinear_inn h'
    · have h' : LargeEvenRecipeOmegaPlus l (2 ^ n) Q := by
        simpa only [LargeEvenRawDatum, ite_eq_right hl] using h
      show (if l = 3 then _ else _)
      rw [ite_eq_right hl]
      exact recipeOmegaPlus_inn h'
  | twD =>
    by_cases hl2 : l = 2
    · have h' : LargeEvenRecipeLinear 2 ((2 ^ n) ^ 2) Q := by
        simpa only [LargeEvenRawDatum, ite_eq_left hl2] using h
      show (if l = 2 then _ else _)
      rw [ite_eq_left hl2]
      exact LocalAnalysis.GLTheoremA.lemma119_recipeLinear_inn h'
    · by_cases hl3 : l = 3
      · have h' : LargeEvenRecipeUnitary 4 (2 ^ n) Q := by
          simpa only [LargeEvenRawDatum, ite_eq_right hl2, ite_eq_left hl3] using h
        show (if l = 2 then _ else if l = 3 then _ else _)
        rw [ite_eq_right hl2, ite_eq_left hl3]
        exact LocalAnalysis.GLTheoremA.lemma119_recipeUnitary_inn h'
      · have h' : LargeEvenRecipeOmegaMinus (l - 1) (2 ^ n) Q := by
          simpa only [LargeEvenRawDatum, ite_eq_right hl2, ite_eq_right hl3] using h
        show (if l = 2 then _ else if l = 3 then _ else _)
        rw [ite_eq_right hl2, ite_eq_right hl3]
        exact recipeOmegaMinus_inn h'
  | E6 => exact recipeChevalley_inn h
  | E7 => exact recipeChevalley_inn h
  | E8 => exact recipeChevalley_inn h
  | F4 => exact recipeChevalley_inn h
  | G2 => exact recipeChevalley_inn h
  | G2der =>
    dsimp only [LargeEvenRawDatum] at h ⊢
    exact recipeG2Derived_inn h
  | twE6 => exact recipeTwisted_inn h
  | triD4 => exact recipeTwisted_inn h
  | twB2 => exact recipeSuzuki_inn h
  | twF4 =>
    dsimp only [LargeEvenRawDatum] at h ⊢
    exact recipeTwF4_inn h
  | twF4der =>
    dsimp only [LargeEvenRawDatum] at h ⊢
    exact recipeTwF4_inn h

theorem ggInnerDiagOn_of_inner {G : Type} [Group G] {Bs X : Subgroup G}
    (hmark : LargeEvenMarking ↥X fun _ _ _ _ _ _ => True)
    (hnorm : Bs ≤ Subgroup.normalizer (X : Set G))
    (hinn : ∀ c ∈ Bs, ∃ n ∈ X, ∀ l ∈ X, c⁻¹ * l * c = n⁻¹ * l * n) :
    GGInnerDiagOn Bs X := by
  obtain ⟨hcomm, lab, hlab, hraw⟩ := hmark
  refine ⟨hcomm, lab, hlab, ?_⟩
  refine largeEvenRawDatum_mono ?_ (largeEvenRawDatum_inn_all hraw)
  rintro R _ I F ⟨⟨hs, hna, θ, -⟩, hInn⟩
  refine ⟨hs, hna, θ, hnorm, fun c hc => ?_⟩
  obtain ⟨n, hnX, hn⟩ := hinn c hc
  let nX : ↥X := ⟨n, hnX⟩
  refine ⟨MulAut.conj ((θ (QuotientGroup.mk nX))⁻¹), hInn ⟨_, rfl⟩, ?_⟩
  intro l l' hl
  have hl' : l' = nX⁻¹ * l * nX := by
    apply Subtype.ext
    show (l' : G) = ((nX : ↥X)⁻¹ : G) * (l : G) * (nX : G)
    rw [hl, hn (l : G) l.2]
  calc (MulAut.conj ((θ (QuotientGroup.mk nX))⁻¹)) (θ (QuotientGroup.mk l))
      = (θ (QuotientGroup.mk nX))⁻¹ * θ (QuotientGroup.mk l) * θ (QuotientGroup.mk nX) := by
        rw [MulAut.conj_apply, inv_inv]
    _ = θ ((QuotientGroup.mk nX)⁻¹ * QuotientGroup.mk l * QuotientGroup.mk nX) := by
        rw [← map_inv, ← map_mul, ← map_mul]
    _ = θ (QuotientGroup.mk (nX⁻¹ * l * nX)) := by
        rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    _ = θ (QuotientGroup.mk l') := by rw [hl']

end CFSG.StandardType

end
