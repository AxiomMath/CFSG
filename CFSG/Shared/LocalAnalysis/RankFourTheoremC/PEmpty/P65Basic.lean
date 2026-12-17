module

public import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Extremal
import CFSG.Goldschmidt.Steps.G310Basic
import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P65Basic
import CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.P65Defs
import CFSG.LocalAnalysis.RankThreeUC.TheoremDClauseCCore
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
open CFSG.Open
open CFSG.RankThreeCoreUniqueness.Helpers
open Subgroup
open CFSG.LocalAnalysis.RankThreeTheoremC (SmallRankPlane SmallRankSylowTwo smallRankR smallRankIsQ8D8)
variable {G : Type} [Group G] [Finite G] {p : ℕ} {P : Sylow p G} {M : Subgroup G} {x : G} {z : G}

public theorem p65_covering_of_le_core (hS : Situation G p P M) (hx : Point P M x)
    (hz : Central P z) {f : ℕ} (hf : f.Prime) (_hfp : f ≠ p) {F : Subgroup G}
    (hF : IsMaxFInvariantIn f (zpowers x ⊔ zpowers z) M F) (hFD : F ≤ rankThreePrimeCore p M) :
    Open.pRank p (P : Subgroup G) ≤ Open.pRank p (M ⊓ normalizer (F : Set G)) ∧
      ∀ m ∈ M, ∃ d ∈ rankThreePrimeCore p M, ∃ n ∈ M ⊓ normalizer (F : Set G), m = d * n := by
  have hprime := hS.prime
  have : Fact p.Prime := ⟨hprime⟩
  have : Fact f.Prime := ⟨hf⟩
  set B : Subgroup G := zpowers x ⊔ zpowers z with hBdef
  set D : Subgroup G := rankThreePrimeCore p M with hDdef
  have hpl : SmallRankPlane p (P : Subgroup G) x z := plane_of_central hS hx hz
  have hB3 : IsPGroup p B := IsPGroup.of_card (n := 2) hpl.card_eq
  have hBM : B ≤ M := (sup_le (zpowers_le.mpr hx.mem) (zpowers_le.mpr hz.mem)).trans hS.sylow_le
  obtain ⟨⟨hFM, hF2, hBF⟩, hmax⟩ := hF
  obtain ⟨hDM, hMD, hDp⟩ := CFSG.LocalAnalysis.RankThreeUC.rankThreePrimeCore_spec p M
  have hD3 : ¬ p ∣ Nat.card D := (Nat.Prime.coprime_iff_not_dvd hprime).mp hDp
  have hBD : B ≤ normalizer (D : Set G) := hBM.trans hMD
  have hFsyl : fusionIsSylowIn f F D := by
    obtain ⟨R, hRsyl, hFR, hBR⟩ := CFSG.Goldschmidt.G310.exists_invariant_sylow_containing
      hprime hf hB3 hD3 hBD hFD hF2 hBF
    have hRF : R = F := hmax R ⟨hRsyl.1.trans hDM, hRsyl.2.1, hBR⟩ hFR
    rwa [← hRF]
  have hbotp : IsPGroup p (⊥ : Subgroup G) := IsPGroup.of_card (n := 0) (by simp)
  refine ⟨?_, fun m hm => ?_⟩
  ·
    have hbotf : IsPGroup f (⊥ : Subgroup G) := IsPGroup.of_card (n := 0) (by simp)
    have hPD : (P : Subgroup G) ≤ normalizer (D : Set G) := hS.sylow_le.trans hMD
    have hPbot : (P : Subgroup G) ≤ normalizer ((⊥ : Subgroup G) : Set G) := by
      rw [normalizer_eq_top_iff.mpr inferInstance]
      exact le_top
    obtain ⟨S, hSsyl, -, hPS⟩ := CFSG.Goldschmidt.G310.exists_invariant_sylow_containing
      hprime hf P.isPGroup hD3 hPD bot_le hbotf hPbot
    obtain ⟨c, hc, hFc⟩ := CFSG.Goldschmidt.G310.exists_conj_of_invariant_sylows
      hprime hf hbotp hD3 bot_le hSsyl hFsyl bot_le bot_le
    have hcM : c ∈ M := hDM (mem_inf.mp hc).1
    have hle : (P : Subgroup G).map (MulAut.conj c).toMonoidHom ≤ M ⊓ normalizer (F : Set G) := by
      refine le_inf ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        exact M.mul_mem (M.mul_mem hcM (hS.sylow_le ha)) (M.inv_mem hcM)
      · rw [hFc, ← Subgroup.map_equiv_normalizer_eq]
        exact map_mono hPS
    calc Open.pRank p (P : Subgroup G)
        = Open.pRank p ((P : Subgroup G).map (MulAut.conj c).toMonoidHom) :=
          (pRank_map_automorphism p hprime.one_lt _ _).symm
      _ ≤ Open.pRank p (M ⊓ normalizer (F : Set G)) :=
          CFSG.SectionRank.pRank_mono hprime.one_lt hle
  ·
    have hFm := p65_fusionIsSylowIn_conj hFsyl (hMD hm)
    obtain ⟨c, hc, hFc⟩ := CFSG.Goldschmidt.G310.exists_conj_of_invariant_sylows
      hprime hf hbotp hD3 bot_le hFsyl hFm bot_le bot_le
    have hcD : c ∈ D := (mem_inf.mp hc).1
    have hn := AGLEmbedding.inv_mul_mem_normalizer_of_map_conj_eq hFc
    exact ⟨c, hcD, c⁻¹ * m, mem_inf.mpr ⟨M.mul_mem (M.inv_mem (hDM hcD)) hm, hn⟩,
      (mul_inv_cancel_left c m).symm⟩

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty
