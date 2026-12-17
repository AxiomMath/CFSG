module

public import CFSG.LocalAnalysis.StandardType.GGNbrLangFNIRows
public import CFSG.LocalAnalysis.StandardType.GGNbrLangFNIRestr
public import CFSG.LocalAnalysis.StandardType.GGNbrLangFNIOne
public import CFSG.LocalAnalysis.StandardType.GGNbrLangFNIVacTwisted
public import CFSG.GroupTheory.CenterlessInnerCentralizer
public import CFSG.LocalAnalysis.ComponentClassification.UnbalancedGSCSuzukiOddCore
public import CFSG.FeitThompson.OddOrderTheorem
public import CFSG.GroupTheory.PCore.SubgroupCore
import CFSG.Shared.LocalAnalysis.ComponentClassification.UnbalancedGSCSuzukiOddCore

public section

namespace CFSG.StandardType

open CFSG.Assembly


theorem kgFieldRestrictionOn_suzuki : KGFieldRestrictionOn (kgfniRow .suzuki) := by
  intro p lab hp hp2 hlab ht3 hrow
  obtain ⟨t, r, n⟩ := lab
  obtain ⟨htag, hdvd⟩ := hrow
  subst htag
  intro Q hraw
  dsimp only [LargeEvenRawDatum, LargeEvenRecipeSuzuki] at hraw ⊢
  obtain ⟨K, hF, hfin, hK, hQ⟩ := hraw
  let := hF
  have := hfin
  let R := LargeEvenCenterQuot (LargeEvenSzGroup ((n - 1) / 2) K)
  let F := LargeEvenMatFieldImage (LargeEvenCenterMk (LargeEvenSzGroup ((n - 1) / 2) K))
  have hS : KGFNITwistedLabel ⟨.twB2, r, n⟩ := by
    simp [KGFNITwistedLabel]
  have hcongr_refl : ∀ {X : Type} [Group X],
      MulAut.congr (MulEquiv.refl X) = MulEquiv.refl (MulAut X) := by
    intro X _
    ext f x
    simp [MulAut.congr, MulEquiv.trans_apply]
  have hself : LargeEvenRawDatum ⟨.twB2, r, n⟩ (fun R' _ _ F' =>
      ∃ e : R ≃* R', F' = MulAut.congr e '' F) := by
    dsimp only [LargeEvenRawDatum, LargeEvenRecipeSuzuki]
    exact ⟨K, inferInstance, inferInstance, hK,
      ⟨MulEquiv.refl R, by rw [hcongr_refl]; exact (Set.image_id F).symm⟩⟩
  obtain ⟨R', _, _, _, ⟨e, _⟩, hsimple', hna'⟩ :=
    largeEvenRawDatum_exists (kgfni_rawSimple_twisted _ hlab hS _ hself)
  have hsimpleR : IsSimpleGroup R := (MulEquiv.isSimpleGroup_congr e).mpr hsimple'
  have hnaR : ∃ a b : R, a * b ≠ b * a := by
    obtain ⟨a, b, hab⟩ := hna'
    exact ⟨e.symm a, e.symm b, fun h => hab (by simpa using congrArg e h)⟩
  have hcenterR : Subgroup.center R = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center R) with hbot | htop
    · exact hbot
    · exfalso
      obtain ⟨a, b, hab⟩ := hnaR
      exact hab (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top a) b).symm
  refine ⟨K, hF, hfin, hK, ⟨hQ, ?_⟩⟩
  intro f hf hord h hI hhp hcomm J hJ f' hf'
  by_cases h1 : h = 1
  · subst h1
    exact kgFieldRestriction_hOne_of_rawImage hp hp2 hlab (kgfni_rawSimple_twisted _ hlab hS)
      hself f hf hord J hJ f' hf'
  · simp only [LargeEvenInnSet, Set.mem_range] at hI
    obtain ⟨s, rfl⟩ := hI
    have hinj := conj_injective_of_center_bot hcenterR
    have hsp : s ^ p = 1 := by
      apply hinj
      rw [map_pow, hhp, map_one]
    have hs1 : s ≠ 1 := fun hs => h1 (by rw [hs, map_one])
    have hperf : ⁅J, J⁆ = J :=
      Subgroup.isPerfect_iff.1 (Group.isPerfect_def.2 hJ.2.2.1)
    have hne : J ≠ ⊥ := by
      intro hbot
      have hNontriv : Nontrivial (↥J ⧸ Subgroup.center ↥J) := hJ.2.2.2.toNontrivial
      have hJnt : Nontrivial ↥J :=
        @Function.Surjective.nontrivial ↥J (↥J ⧸ Subgroup.center ↥J) hNontriv _
          (QuotientGroup.mk'_surjective (Subgroup.center ↥J))
      exact (Subgroup.nontrivial_iff_ne_bot J).mp hJnt hbot
    have hcent : ∀ u ∈ J, u * s = s * u := by
      intro u hu
      have hu' : MulAut.conj s u = u := hJ.1 hu
      rw [MulAut.conj_apply] at hu'
      calc u * s = (s * u * s⁻¹) * s := by rw [hu']
        _ = s * u := by group
    have ha : 1 ≤ (n - 1) / 2 := by
      rw [Nat.one_le_div_iff (by norm_num : 0 < 2)]
      have hn3 : 3 ≤ n := hlab.2.2.2
      omega
    have : Finite R := inferInstance
    exfalso
    exact fniSz_false_of_suzuki_centralizer
      (suzukiModel_largeEvenSz ha K hK hnaR) hp hp2 hsp hs1 hperf hne hcent

end CFSG.StandardType
