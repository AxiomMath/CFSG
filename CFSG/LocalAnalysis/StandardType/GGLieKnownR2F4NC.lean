module

public import CFSG.LocalAnalysis.StandardType.GGLieKnownR2LongF4
public import CFSG.LocalAnalysis.StandardType.GGLieKnownR2ShortF4Iso
public import CFSG.LocalAnalysis.StandardType.GGLieKnownR2ExcNC
public import CFSG.LocalAnalysis.StandardType.GGLieKnownR2CoverNC
public import CFSG.LocalAnalysis.StandardType.GGLieKnownR2ShortTransport
public import CFSG.LocalAnalysis.StandardType.GGSixLSixFiveKnownForms
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.StandardType.LieKnownR2.F4

open CFSG.Open CFSG.StandardType CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.LieType.Ree CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Adjoint CFSG.Blueprint.Chevalley

private theorem l10sf4c_noCentral_maxHeight
    {K : Type} [Field K] [Finite K] [CharP K 2]
    {γ₀ : Fin (f4Datum K).rank → ℤ} (hγ₀ : γ₀ ∈ (f4Datum K).roots)
    (hmax : ∀ δ ∈ (f4Datum K).roots, ∑ i, δ i ≤ ∑ i, γ₀ i) :
    GGRootNoCentralAt (⊤ : Subgroup ↥(adjointGroup .F4 K)) ((f4Datum K).rootGroup γ₀) := by
  have hγθ : γ₀ = CFSG.SeitzReduction.highRoot .F4 :=
    Short.eq_highRoot_of_maxHeight_F4 K hγ₀ hmax
  have hR : (f4Datum K).rootGroup γ₀ =
      (rootSubgroup .F4 K (CFSG.SeitzReduction.highRoot .F4)).subgroupOf (adjointGroup .F4 K) := by
    rw [hγθ]
    change rootGroup (rootOperatorFamily .F4) K (CFSG.SeitzReduction.highRoot .F4) =
      (rootSubgroup .F4 K (CFSG.SeitzReduction.highRoot .F4)).subgroupOf (adjointGroup .F4 K)
    rw [rootGroup_of_isRoot (CFSG.SeitzReduction.isRoot_highRoot .F4)]
    exact ((rootOperatorFamily .F4).subgroupOf_rootSubgroup_eq K
      ⟨CFSG.SeitzReduction.highRoot .F4, CFSG.SeitzReduction.isRoot_highRoot .F4⟩).symm
  rw [hR]
  intro A B hRA hAB hB hNA hNB hc
  simp only [top_inf_eq] at hB hNA hNB hc
  exact POmega.forms_noCentral_of_noCentralAt
    (rootSubgroup_le_adjointGroup (CFSG.SeitzReduction.highRoot .F4))
    (ExcNC.rootNoCentral_highRoot_exc .F4 (Or.inr (Or.inr (Or.inr rfl))) K)
    A B hRA hAB hB hNA hNB hc

private theorem l10sf4c_noCentral_long
    {K : Type} [Field K] [Finite K] [CharP K 2]
    {β : Fin (f4Datum K).rank → ℤ} (hl : GGLongRoot (f4Datum K) β) :
    GGRootNoCentralAt (⊤ : Subgroup ↥(adjointGroup .F4 K)) ((f4Datum K).rootGroup β) := by
  obtain ⟨w, γ₀, hγ₀, hmax, hβeq⟩ := hl
  have hNC : GGRootNoCentralAt (⊤ : Subgroup ↥(adjointGroup .F4 K))
      ((f4Datum K).rootGroup γ₀) :=
    l10sf4c_noCentral_maxHeight hγ₀ hmax
  have hct := LieType.Steinberg.Adjoint.f4_isCTGroupDatum K
  have hact := CFSG.LieType.Steinberg.actsAs_nrep hct w
  have hmap : ((f4Datum K).rootGroup γ₀).map
      (MulAut.conj (CFSG.LieType.Steinberg.nrep hct w)).toMonoidHom =
        (f4Datum K).rootGroup β := by
    rw [hact γ₀ hγ₀, ← hβeq]
  have h := SpecialLinearNC.noCentral_top_map_mulEquiv
    (MulAut.conj (CFSG.LieType.Steinberg.nrep hct w)) hNC
  rwa [hmap] at h

private theorem l10sf4c_noCentral_root
    {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]
    {β : Fin (f4Datum K).rank → ℤ} (hβ : β ∈ (f4Datum K).roots) :
    GGRootNoCentralAt (⊤ : Subgroup ↥(adjointGroup .F4 K)) ((f4Datum K).rootGroup β) := by
  rcases Classical.em (GGLongRoot (f4Datum K) β) with hl | hs
  · exact l10sf4c_noCentral_long hl
  · obtain ⟨β', hβ', hmapβ, -, hlong⟩ :=
      Short.finiteExceptionalAut_F4_map_rootGroup K hβ
    have hNCβ' : GGRootNoCentralAt (⊤ : Subgroup ↥(adjointGroup .F4 K))
        ((f4Datum K).rootGroup β') := l10sf4c_noCentral_long (hlong.mpr hs)
    have hgoal : ((f4Datum K).rootGroup β').map
        (ReeTag.F4.finiteExceptionalAut K).symm.toMonoidHom =
          (f4Datum K).rootGroup β := by
      rw [← hmapβ]
      exact map_symm_map_mulEquiv (ReeTag.F4.finiteExceptionalAut K) ((f4Datum K).rootGroup β)
    have h := SpecialLinearNC.noCentral_top_map_mulEquiv
      (ReeTag.F4.finiteExceptionalAut K).symm hNCβ'
    rwa [hgoal] at h

theorem ggRootNoCentral_f4
    {n f : ℕ}
    {β : Fin (ggU .F4 n f).D.rank → ℤ} (hβ : β ∈ (ggU .F4 n f).D.roots)
    (u : (ggU .F4 n f).K) :
    GGRootNoCentralAt (⊤ : Subgroup (ggU .F4 n f).K)
      (ggRootSub (ggU .F4 n f).D (MonoidHom.id (ggU .F4 n f).K) β u) := by
  have hNC : GGRootNoCentralAt (⊤ : Subgroup (ggU .F4 n f).K)
      ((ggU .F4 n f).D.rootGroup β) :=
    l10sf4c_noCentral_root (K := GaloisField 2 f) hβ
  have hmap : ((ggU .F4 n f).D.rootGroup β).map (MulAut.conj u).toMonoidHom =
      ggRootSub (ggU .F4 n f).D (MonoidHom.id (ggU .F4 n f).K) β u := by
    simp only [ggRootSub, Subgroup.map_id]
  have h := SpecialLinearNC.noCentral_top_map_mulEquiv (MulAut.conj u) hNC
  rwa [hmap] at h

theorem ggRootNoCentralAt_ggU_f4
    {n f : ℕ} {X : Type} [Group X] [Finite X]
    (φ : (ggU .F4 n f).K →* X) (hker : φ.ker ≤ Subgroup.center (ggU .F4 n f).K)
    {β : Fin (ggU .F4 n f).D.rank → ℤ} (hβ : β ∈ (ggU .F4 n f).D.roots)
    (u : (ggU .F4 n f).K) :
    GGRootNoCentralAt φ.range (ggRootSub (ggU .F4 n f).D φ β u) := by
  have hcenter : Subgroup.center (ggU .F4 n f).K = ⊥ :=
    center_adjointGroup_eq_bot (τ := .F4) (K := GaloisField 2 f)
  have hker_bot : φ.ker = ⊥ := le_bot_iff.mp (hker.trans (le_of_eq hcenter))
  have hodd : Odd (Nat.card φ.ker) := by
    rw [hker_bot, Subgroup.card_bot]
    exact odd_one
  have hR : IsPGroup 2 (ggRootSub (ggU .F4 n f).D (MonoidHom.id (ggU .F4 n f).K) β u) :=
    Short.rootGroup_isPGroup_F4 hβ u rfl
  have hbase : GGRootNoCentralAt (⊤ : Subgroup (ggU .F4 n f).K)
      (ggRootSub (ggU .F4 n f).D (MonoidHom.id (ggU .F4 n f).K) β u) :=
    ggRootNoCentral_f4 hβ u
  have h := SpecialLinearNC.ggRootNoCentralAt_map_of_odd_central_ker φ hker hodd hR hbase
  have hgoal : (ggRootSub (ggU .F4 n f).D (MonoidHom.id (ggU .F4 n f).K) β u).map φ =
      ggRootSub (ggU .F4 n f).D φ β u :=
    (Short.ggRootSub_eq_map (ggU .F4 n f).D φ β u).symm
  rwa [hgoal] at h

end CFSG.StandardType.LieKnownR2.F4
