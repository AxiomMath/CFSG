module

public import CFSG.LocalAnalysis.StandardType.GGPsiDiagInner
public import CFSG.LieType.Steinberg.BruhatWeyl
import Mathlib.Tactic.Group

public section

namespace CFSG.StandardType

open CFSG.LieType.Universal CFSG.LieType.RootSystem CFSG.LieType.Steinberg
  CFSG.LieType.CurtisTits

theorem ggStdPos_transitive_of_chevalleyExtras {K : Type*} [Group K] {D : UniversalRootDatum K}
    {n : Fin D.rank → K} {H : Fin D.rank → Subgroup K} {F : Type*} [Field F] [Finite F]
    [CharP F 2] {x : (Fin D.rank → ℤ) → F → K}
    {C : (Fin D.rank → ℤ) → (Fin D.rank → ℤ) → ℕ × ℕ → ℤ}
    {O : CommOrder (CFSG.LieType.Steinberg.RootSystem.ofCartan D.isFiniteType D.divisible)}
    (hct : IsCTGroupDatum (coxeterMatrix D.isFiniteType).toCoxeterSystem
      (weylAction D.isFiniteType) D.roots D.rootGroup n H)
    (hE : ChevalleyExtras D F x C O) (hdiv : D.divisible = ∅) :
    ∀ γ ∈ D.roots, ∀ y ∈ D.rootGroup γ, ∀ y' ∈ D.rootGroup γ, y ≠ 1 → y' ≠ 1 →
      ∃ t ∈ ggTorus D, t * y * t⁻¹ = y' := by
  rintro γ (⟨w, j, rfl⟩ | ⟨w, j, hj, -⟩) y hy y' hy' hy1 hy'1
  swap
  · rw [hdiv] at hj
    exact absurd hj (Set.notMem_empty j)
  have hγ : weylAction D.isFiniteType w (Pi.single j 1) ∈ D.roots :=
    weylAction_mem_roots _ w (AGLEmbeddingD2.Tits.GN516.CardPar.cpSingleMem j)
  have hm := actsAs_nrep hct w
  set m := nrep hct w
  have hpar := hE.param (Pi.single j 1) (AGLEmbeddingD2.Tits.GN516.CardPar.cpSingleMem j)
  have hx0 : x (Pi.single j 1) 0 = 1 := by
    have h := hpar.2.1 0 0
    rw [add_zero] at h
    exact left_eq_mul.mp h
  have hmem : ∀ z ∈ D.rootGroup (weylAction D.isFiniteType w (Pi.single j 1)), z ≠ 1 →
      ∃ a : F, a ≠ 0 ∧ x (Pi.single j 1) a = m⁻¹ * z * m := by
    intro z hz hz1
    have h := hm.inv_conj_mem hγ hz
    rw [weylAction_inv_apply_apply] at h
    obtain ⟨a, ha⟩ := (hpar.1 _).mp h
    refine ⟨a, fun ha0 => hz1 ?_, ha⟩
    rw [ha0, hx0] at ha
    calc z = m * (m⁻¹ * z * m) * m⁻¹ := by group
      _ = 1 := by rw [← ha]; group
  obtain ⟨a, ha0, ha⟩ := hmem y hy hy1
  obtain ⟨b, hb0, hb⟩ := hmem y' hy' hy'1
  obtain ⟨r, hr⟩ := isSquare_of_charTwo' (b / a)
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact div_ne_zero hb0 ha0 hr
  set s : Fˣ := Units.mk0 r hr0
  have hs : PsiDiag.torusElt x j s * x (Pi.single j 1) a * (PsiDiag.torusElt x j s)⁻¹ =
      x (Pi.single j 1) b := by
    rw [PsiDiag.torusElt_conj hE j s (AGLEmbeddingD2.Tits.GN516.CardPar.cpSingleMem j), coroot_single,
      D.isFiniteType.isGeneralizedCartan.diag j]
    congr 1
    show ((s ^ (2 : ℤ) : Fˣ) : F) * a = b
    rw [zpow_two, Units.val_mul, Units.val_mk0, ← hr, div_mul_cancel₀ b ha0]
  refine ⟨m * PsiDiag.torusElt x j s * m⁻¹, conj_mem_ggTorus_of_actsAs
    (torusElt_mem_ggTorus hE j s) hm, ?_⟩
  calc m * PsiDiag.torusElt x j s * m⁻¹ * y * (m * PsiDiag.torusElt x j s * m⁻¹)⁻¹ =
      m * (PsiDiag.torusElt x j s * (m⁻¹ * y * m) * (PsiDiag.torusElt x j s)⁻¹) * m⁻¹ := by
        group
    _ = m * (m⁻¹ * y' * m) * m⁻¹ := by rw [← ha, hs, hb]
    _ = y' := by group

end CFSG.StandardType

end
