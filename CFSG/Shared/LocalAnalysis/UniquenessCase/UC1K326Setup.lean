module

public import CFSG.LocalAnalysis.UniquenessCase.UC1K326Setup
import CFSG.GroupTheory.IsSylowOfMapOfKerPrimeNotDvd
import CFSG.GroupTheory.SteinbergBSQuotientLifting

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.Ctx82E3.A10Frame
open CFSG.LocalAnalysis.UniquenessCase.UC22.InS3
variable {G : Type} [Group G] [Finite G]

public theorem exists_sylow_quotient_zwr {H P' : Subgroup G} (hP'leH : P' ≤ H)
    (hPG : CFSG.ABGLocalTools.IsSylowOf 3 P' ⊤) (e : ↥P' ≃* UC326.ZWr 1) :
    ∃ S : Sylow 3 (↥H ⧸ CFSG.pPrimeCore 3 ↥H),
      Nonempty (↥(S : Subgroup (↥H ⧸ CFSG.pPrimeCore 3 ↥H)) ≃* UC326.ZWr 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hOnotdvd : ¬ 3 ∣ Nat.card ↥(CFSG.pPrimeCore 3 ↥H) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
      (CFSG.pPrimeCore_coprime_card (p := 3) (G := ↥H))
  let π : ↥H →* (↥H ⧸ CFSG.pPrimeCore 3 ↥H) := QuotientGroup.mk' (CFSG.pPrimeCore 3 ↥H)
  have hπsurj : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : ¬ 3 ∣ Nat.card ↥(MonoidHom.ker π) := by
    rw [show MonoidHom.ker π = CFSG.pPrimeCore 3 ↥H from QuotientGroup.ker_mk' _]
    exact hOnotdvd
  have hP'H_sylow : CFSG.ABGLocalTools.IsSylowOf 3 (P'.subgroupOf H) ⊤ := by
    refine (CFSG.ABGLocalTools.isSylowOf_map_subtype_iff (p := 3) (K := H)).mp ?_
    simpa [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hP'leH,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype] using hPG.of_le hP'leH le_top
  have hSsub_sylow : CFSG.ABGLocalTools.IsSylowOf 3 ((P'.subgroupOf H).map π) ⊤ := by
    have h1 := CFSG.isSylowOf_map_of_not_dvd_card_ker π hπsurj (p := 3) Nat.prime_three
      hker hP'H_sylow
    simpa [Subgroup.map_top_of_surjective π hπsurj] using h1
  obtain ⟨-, hPp, hdvd⟩ := CFSG.ABGLocalTools.isSylowOf_iff.mp hSsub_sylow
  have hdvd' : ¬ 3 ∣ ((P'.subgroupOf H).map π).index := by simpa using hdvd
  have hcoe : (hPp.toSylow hdvd' : Subgroup (↥H ⧸ CFSG.pPrimeCore 3 ↥H)) =
      (P'.subgroupOf H).map π := IsPGroup.toSylow_coe hPp hdvd'
  have hfinj : Function.Injective (π.comp (P'.subgroupOf H).subtype) :=
    CFSG.GroupTheory.SteinbergBS.injective_mk'_comp_subtype (p := 3)
      (N := CFSG.pPrimeCore 3 ↥H) hOnotdvd hP'H_sylow.isPGroup
  have hrange : (π.comp (P'.subgroupOf H).subtype).range = (P'.subgroupOf H).map π := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  refine ⟨hPp.toSylow hdvd', ⟨?_⟩⟩
  exact (MulEquiv.subgroupCongr hcoe).trans
    (((MonoidHom.ofInjective hfinj).trans (MulEquiv.subgroupCongr hrange)).symm.trans
      ((Subgroup.subgroupOfEquivOfLe hP'leH).trans e))

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.Ctx82E3.A10Frame
