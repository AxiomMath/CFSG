module

public import CFSG.LocalAnalysis.RankThreeTheoremC.AGL81ParabCommSpBlock
public import CFSG.LocalAnalysis.RankThreeTheoremC.AGL81ParabCommSpRes
import CFSG.LocalAnalysis.AGLEmbedding.LeviBlockLinData
import CFSG.LinearAlgebra.LinearGroups.ProjectiveSimple
import CFSG.Quasithin.SteinbergBKCentralCoreRootKillsKernel
import CFSG.LocalAnalysis.RankThreeTheoremC.AGL81RankOneCentLinUnitParabGroup
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.Sp

open Matrix CFSG.AGLEmbedding.LeviBlock CFSG.LocalAnalysis.ComponentInitial
  CFSG.Assembly.LowTwoRank
open SymplecticHigher (flagStabilizer)

section GeneralLinear

variable {K : Type} [Field K]

theorem pCore_specialLinear_eq_bot [Finite K] [CharP K 2] (m : ℕ) :
    CFSG.pCore 2 (SpecialLinearGroup (Fin m) K) = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have := subsingleton_specialLinear_of_lt_two (K := K) hm
    exact Subsingleton.elim _ _
  rcases hm.eq_or_lt with rfl | hm3
  · classical
    have := Fintype.ofFinite K
    obtain ⟨n, -, hn⟩ := FiniteField.card K 2
    exact CFSG.Quasithin.SteinbergBK.pCore_two_specialLinearGroup_eq_bot n.pos
      (by rw [Nat.card_eq_fintype_card]; exact hn)
  · have hSL : CFSG.Open.IsQuasisimple (SpecialLinearGroup (Fin m) K) := by
      classical
      exact ⟨(CFSG.LinearGroups.special_linear_isPerfect hm (Or.inl hm3)).commutator_eq_top,
        (CFSG.LinearGroups.linear_projective_simple hm (Or.inl hm3)).2.1⟩
    rcases GLTheoremB.MovingAround.Claims139.quasisimple_normal hSL CFSG.pCore_normal with htop | hc
    · exfalso
      have hP : IsPGroup 2 (SpecialLinearGroup (Fin m) K) := by
        have h := CFSG.pCore_isPGroup (p := 2) (G := SpecialLinearGroup (Fin m) K)
        rw [htop] at h
        exact h.of_equiv Subgroup.topEquiv
      have := hP.isNilpotent
      exact ClassicalInvolution.not_isSolvable_of_open_isQuasisimple hSL inferInstance
    · rw [eq_bot_iff]
      intro s hs
      obtain ⟨k, hk⟩ := CFSG.pCore_isPGroup (p := 2) (G := SpecialLinearGroup (Fin m) K) ⟨s, hs⟩
      have hsk : s ^ 2 ^ k = 1 := congrArg Subtype.val hk
      have hcomm : ∀ x ∈ (SpecialLinearGroup.toGL :
          SpecialLinearGroup (Fin m) K →* GL (Fin m) K).range,
          SpecialLinearGroup.toGL s * x = x * SpecialLinearGroup.toGL s := by
        rintro _ ⟨g, rfl⟩
        rw [← map_mul, ← map_mul]
        exact congrArg _ (Subgroup.mem_center_iff.mp (hc hs) g).symm
      have h1 : SpecialLinearGroup.toGL s = 1 :=
        eq_one_of_mem_center_of_pow_two_pow (mem_center_of_commute_with_range_toGL hcomm)
          (by rw [← map_pow, hsk, map_one])
      exact SpecialLinearGroup.toGL_injective (by rw [h1, map_one])

theorem eq_bot_of_isPGroup_normal_gl [Finite K] [CharP K 2] {m : ℕ}
    {T : Subgroup (GL (Fin m) K)} [hTn : T.Normal] (hT : IsPGroup 2 T) : T = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set ρ : SpecialLinearGroup (Fin m) K →* GL (Fin m) K := SpecialLinearGroup.toGL
  have hnorm : (T.comap ρ).Normal := hTn.comap ρ
  have hle : T.comap ρ ≤ CFSG.pCore 2 (SpecialLinearGroup (Fin m) K) :=
    le_sSup ⟨hnorm, hT.comap_of_injective ρ SpecialLinearGroup.toGL_injective⟩
  rw [pCore_specialLinear_eq_bot] at hle
  rw [eq_bot_iff]
  intro t ht
  have hcomm : ∀ s ∈ ρ.range, t * s = s * t := by
    rintro _ ⟨g, rfl⟩
    have h1 : ρ g * t * (ρ g)⁻¹ ∈ T := hTn.conj_mem t ht _
    have h2 : ρ g * t * (ρ g)⁻¹ * t⁻¹ ∈ T := T.mul_mem h1 (T.inv_mem ht)
    obtain ⟨g', hg'⟩ : ρ g * t * (ρ g)⁻¹ * t⁻¹ ∈ ρ.range := by
      have h3 : t * (ρ g)⁻¹ * t⁻¹ ∈ ρ.range :=
        conj_mem_range_toGL t (ρ.range.inv_mem ⟨g, rfl⟩)
      simpa only [mul_assoc] using ρ.range.mul_mem (⟨g, rfl⟩ : ρ g ∈ ρ.range) h3
    have hg'1 : g' = 1 := Subgroup.mem_bot.mp (hle (by rw [Subgroup.mem_comap, hg']; exact h2))
    rw [hg'1, map_one] at hg'
    exact ((mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hg'.symm))).symm
  obtain ⟨k, hk⟩ := hT ⟨t, ht⟩
  exact eq_one_of_mem_center_of_pow_two_pow (mem_center_of_commute_with_range_toGL hcomm)
    (congrArg Subtype.val hk)

end GeneralLinear

section LeviNormal

variable {r : ℕ} {K : Type} [Field K] [Finite K] [CharP K 2] {I : Set ℕ}
  (hI : ∀ i ∈ I, i ≤ r) {t : ℕ} (htI : t ∈ I)

omit [Finite K] [CharP K 2] in
theorem spFlagCutHom_surjective {b : ℕ} (hb : b ∈ I) :
    Function.Surjective (spFlagCutHom (K := K) hI (spFlagPrev_mem I b) hb) := fun A =>
  ⟨⟨spFlagCutEmb (spFlagPrev I b) b (hI b hb) A,
    spFlagCutEmb_mem hI _ (fun _ hc => le_spFlagPrev_or_le hc) A⟩, cutHom_cutEmb hI hb A⟩

include htI in
omit [Finite K] [CharP K 2] in
theorem spFlagResHom_surjective (hmax : ∀ c ∈ I, c ≤ t) :
    Function.Surjective (spFlagResHom (K := K) hI htI) := fun c =>
  ⟨⟨spFlagResEmb t c, spFlagResEmb_mem hI hmax c⟩, AGLEmbedding.LeviBlock.spFlagResHom_resEmb hI htI hmax c⟩

include hI htI in
theorem le_ker_spFlagLeviHom_of_normal_isPGroup (_hI1 : ∀ i ∈ I, 1 ≤ i)
    (hmax : ∀ c ∈ I, c ≤ t) (R : Subgroup ↥(flagStabilizer r K I)) [hR : R.Normal]
    (hRp : IsPGroup 2 R) : R ≤ (spFlagLeviHom hI htI).ker := by
  intro x hx
  rw [MonoidHom.mem_ker]
  refine leviHom_eq_one_of_blocks hI htI (fun b hb => ?_) ?_
  · have hβ := spFlagCutHom_surjective (K := K) hI hb
    have : (R.map (spFlagCutHom (K := K) hI (spFlagPrev_mem I b) hb)).Normal := hR.map _ hβ
    have hbot := eq_bot_of_isPGroup_normal_gl (hRp.map (spFlagCutHom (K := K) hI
      (spFlagPrev_mem I b) hb))
    have hmem : spFlagCutHom (K := K) hI (spFlagPrev_mem I b) hb x ∈
        R.map (spFlagCutHom (K := K) hI (spFlagPrev_mem I b) hb) := ⟨x, hx, rfl⟩
    rw [hbot] at hmem
    exact Subgroup.mem_bot.mp hmem
  · have hβ := spFlagResHom_surjective (K := K) hI htI hmax
    have : (R.map (spFlagResHom (K := K) hI htI)).Normal := hR.map _ hβ
    have hbot := eq_bot_of_isPGroup_normal_statedSp (r - t)
      (hRp.map (spFlagResHom (K := K) hI htI))
    have hmem : spFlagResHom (K := K) hI htI x ∈ R.map (spFlagResHom (K := K) hI htI) :=
      ⟨x, hx, rfl⟩
    rw [hbot] at hmem
    exact Subgroup.mem_bot.mp hmem

end LeviNormal

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.ParabComm.Sp
