module

public import CFSG.LocalAnalysis.ComponentClassification.GSYard02Simple
public import CFSG.LocalAnalysis.ComponentClassification.GSYard02CoverGH
public import CFSG.LocalAnalysis.SectionRank.AmbientRank
public import CFSG.Sporadic.Recognition.LyonsSimsEndgame
import CFSG.Shared.LocalAnalysis.SectionRank.SQT_2

public section

namespace CFSG.ComponentClassification.Sol76.Sig.GSYard02

open CFSG Subgroup
open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier
open Certificates.certificate3085 (lySeed)

theorem leafLy_of_coverAlt
    (hA : CoverLeafAlt) : LeafSporadic .Ly := by
  intro X _ _ _ hgen hsp
  obtain ⟨e⟩ := hsp
  have eJ : X ≃* ↥(J lySeed) := e.trans (lyEquivJ lySeed)
  have : Finite ↥(J lySeed) := Finite.of_equiv X eJ.toEquiv
  have hJgen : GH74.Gen4 ↥(J lySeed) := GH74.Gen4.of_mulEquiv eJ hgen
  have hz : Nat.card (Subgroup.center (lyC lySeed)) = 2 := card_center_lyC
  have hzne : Subgroup.center (lyC lySeed) ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hz
    omega
  have hzp : IsPGroup 2 (Subgroup.center (lyC lySeed)) :=
    IsPGroup.of_card (n := 1) (hz.trans (by norm_num))
  have hzc : IsCyclic (Subgroup.center (lyC lySeed)) := isCyclic_of_prime_card hz
  have hr : 3 ≤ CFSG.pRank 2 (lyC lySeed) := by
    rw [CFSG.SectionRank.pRank_coe_eq_openPRank 2 (lyC lySeed)]
    obtain ⟨hEA, hcardE⟩ := (ea16_iff lyE1).2 (Or.inl rfl)
    have hEJ : CFSG.IsElementaryAbelian 2 ↥(lyE1.map (lyS lySeed).subtype) :=
      CFSG.IsElementaryAbelian.map_subtype
    have hcard4 : Nat.card ↥(lyE1.map (lyS lySeed).subtype) = 2 ^ 4 := by
      rw [Subgroup.card_map_of_injective (lyS lySeed).subtype_injective, hcardE]; norm_num
    have hle : lyE1.map (lyS lySeed).subtype ≤ lyC lySeed := by
      rintro _ ⟨x, -, rfl⟩
      exact lyS_le_lyC x.2
    have h4 := CFSG.SectionRank.le_pRank (by norm_num : (1 : ℕ) < 2) hle
      ((CFSG.SectionRank.isElementaryAbelian_iff_isElemAbelian 2 _).1 hEJ) hcard4
    omega
  have hgenC : GH74.Gen4 ↥(lyC lySeed) := GH74.Gen4.subgroup (lyC lySeed) hJgen
  have hCover : CoverHyp (lyC lySeed) := ⟨isQuasisimple_lyC, hzne, hzp, hzc, hr, hgenC⟩
  have hC : SylowFourJoined ↥(lyC lySeed) :=
    hA (lyC lySeed) hCover 11 (by norm_num) (by norm_num) ⟨lyCenterEquiv⟩
  have hfac : (Nat.card ↥(lyC lySeed)).factorization 2 = 8 := by
    rw [CFSG.Sporadic.Recognition.LyonsSims.card_lyC,
      show (39916800 : ℕ) = 2 ^ 8 * 155925 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  have hcardP : Nat.card ↥((lyS lySeed).subgroupOf (lyC lySeed)) =
      2 ^ (Nat.card ↥(lyC lySeed)).factorization 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe lyS_le_lyC).toEquiv, card_lyS, hfac];
      norm_num
  have hPS : (Sylow.ofCard ((lyS lySeed).subgroupOf (lyC lySeed)) hcardP :
        Subgroup ↥(lyC lySeed)).map (lyC lySeed).subtype =
      (lySylow : Subgroup ↥(J lySeed)) := by
    rw [lySylow_coe]
    show ((lyS lySeed).subgroupOf (lyC lySeed)).map (lyC lySeed).subtype = lyS lySeed
    rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left lyS_le_lyC]
  have hSJ : SylowFourJoined ↥(J lySeed) :=
    sylowFourJoined_of_le (lyC lySeed)
      (Sylow.ofCard ((lyS lySeed).subgroupOf (lyC lySeed)) hcardP) lySylow hPS hC
  exact @SylowFourJoined.of_mulEquiv ↥(J lySeed) (Subgroup.toGroup (J lySeed)) X _ _ eJ.symm hSJ

end CFSG.ComponentClassification.Sol76.Sig.GSYard02
