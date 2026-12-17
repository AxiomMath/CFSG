module

public import CFSG.LocalAnalysis.ComponentClassification.GrSLitHeldBasic
public import CFSG.LocalAnalysis.ComponentClassification.GrSLitInputs
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoFoundationFinal
public import CFSG.LocalAnalysis.ComponentClassification.RankTwoM11
public import CFSG.LocalAnalysis.OddStandard.RankTwoHeFlat
import CFSG.LocalAnalysis.ComponentClassification.StandardSubgroupAPI
import CFSG.LocalAnalysis.SectionRank.AmbientRank
import CFSG.Shared.LocalAnalysis.SectionRank.SQT_2

public section

namespace CFSG.ComponentClassification.GrSLit

open CFSG Subgroup

namespace ASHe

theorem not_normal {G : Type} [Group G] [Finite G]
    (hsF : IsSimpleGroup ↥(GeneralizedFitting.subgroup G)) {L : Subgroup G}
    (heven : Even (Nat.card ↥(centralizer (L : Set G))))
    (hnab : ∃ a b : ↥L, a * b ≠ b * a) : ¬ L.Normal := by
  intro hN
  set F := GeneralizedFitting.subgroup G with hFdef
  set C := centralizer (L : Set G) with hCdef
  have hFn : F.Normal := GeneralizedFitting.normal G
  have hCn : C.Normal := Subgroup.normal_centralizer
  have hCF : centralizer (F : Set G) ≤ F := GeneralizedFitting.centralizer_le G
  have hnorm : ((C ⊓ F).subgroupOf F).Normal := Subgroup.Normal.subgroupOf inferInstance F
  rcases @IsSimpleGroup.eq_bot_or_eq_top_of_normal _ _ hsF _ hnorm with h | h
  ·
    rw [Subgroup.subgroupOf_eq_bot] at h
    have hinf : C ⊓ F = ⊥ := disjoint_self.mp (h.mono_right inf_le_right)
    have hcomm : ⁅C, F⁆ = ⊥ := le_bot_iff.mp (hinf ▸ Subgroup.commutator_le_inf C F)
    have hCle : C ≤ F := (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm).trans hCF
    have hC : C = ⊥ := by rw [← hinf, inf_eq_left.mpr hCle]
    rw [hC, Subgroup.card_bot] at heven
    exact Nat.not_even_one heven
  ·
    rw [Subgroup.subgroupOf_eq_top] at h
    have hFC : F ≤ C := h.trans inf_le_left
    have hLF : L ≤ F := (Subgroup.le_centralizer_iff.mp hFC).trans hCF
    obtain ⟨a, b, hab⟩ := hnab
    apply hab
    have ha : (a : G) ∈ C := hFC (hLF a.2)
    exact Subtype.ext ((mem_centralizer_iff.mp ha (b : G) b.2).symm)

end ASHe

theorem aschbacherSeitzHeldInput_holds :
    AschbacherSeitzHeldInput := by
  intro G _ _ hK hsF _ L hstd ⟨e⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsSimpleGroup Blueprint.NativeSporadic.He := Sporadic.He.isSimpleGroup_He
  have heven : Even (Nat.card ↥(centralizer (L : Set G))) := hstd.2.1
  have hZHe : center Blueprint.NativeSporadic.He = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center Blueprint.NativeSporadic.He) with
      h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := exists_mul_ne_held
      have hb : b ∈ center Blueprint.NativeSporadic.He := by
        rw [h]
        exact mem_top b
      exact hab (mem_center_iff.mp hb a)
  have hnab : ∃ a b : ↥L, a * b ≠ b * a := by
    obtain ⟨a, b, hab⟩ := exists_mul_ne_held
    exact ⟨e.symm a, e.symm b, fun h => hab (by simpa using congrArg e h)⟩
  have hnn : ¬ L.Normal := ASHe.not_normal hsF heven hnab
  rw [SectionRank.pRank_coe_eq_openPRank]
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := ↥(centralizer (L : Set G))) 2
    (even_iff_two_dvd.mp heven)
  have hge : 1 ≤ CFSG.Open.pRank 2 (centralizer (L : Set G)) :=
    ASHe.one_le_openPRank_of_mem t.2 (by rw [Subgroup.orderOf_coe, ht])
  have hle : CFSG.Open.pRank 2 (centralizer (L : Set G)) ≤ 1 := by
    by_contra hlt
    have h2 : 2 ≤ CFSG.Open.pRank 2 (centralizer (L : Set G)) := by omega
    have hZL : center ↥L = ⊥ := by
      rw [eq_bot_iff]
      intro z hz
      have hz' : e z ∈ center Blueprint.NativeSporadic.He := by
        rw [mem_center_iff] at hz ⊢
        intro g
        obtain ⟨y, rfl⟩ := e.surjective g
        rw [← map_mul, ← map_mul, hz y]
      rw [hZHe, mem_bot, MulEquiv.map_eq_one_iff] at hz'
      exact mem_bot.mpr hz'
    have heQ : ↥L ⧸ center ↥L ≃* Blueprint.NativeSporadic.He :=
      (QuotientGroup.quotientMulEquivOfEq hZL).trans (QuotientGroup.quotientBot.trans e)
    have hstd' : CFSG.Open.standardComponentIsStandard L :=
      IsStandardSubgroup.standardComponentIsStandard hstd
    have hyp : RankTwoStandard.RankTwoHyp G L := ⟨hK, hstd', hnn, h2⟩
    have hspor : Blueprint.NativeSporadic.IsSporadic (RankTwoStandard.rankTwoQuot L) .He := ⟨heQ⟩
    have hRT : OddStandard.RankTwoHeStandard :=
      OddStandard.rankTwoHeStandard_of_flat RankTwoFoundation.thm5Flat
    exact hRT G L hyp hspor
  omega

end CFSG.ComponentClassification.GrSLit
