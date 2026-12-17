module

public import CFSG.LocalAnalysis.StandardType.GGNbrWeylTypeDefs
public import CFSG.LocalAnalysis.StandardType.GGNbrTableBOrthPlus

import CFSG.LocalAnalysis.StandardType.GGTypeANbrTableBPSL
import CFSG.LocalAnalysis.StandardType.GGTypeANbrTableBRefl
import CFSG.LocalAnalysis.StandardType.GGTypeANbrTableBAutCard
import CFSG.LocalAnalysis.StandardType.GGTableBTypeATransport
import CFSG.LocalAnalysis.StandardType.GGTorusWeylTypeEven
import CFSG.LocalAnalysis.StandardType.GGTorusWeylTypePerm
import CFSG.LocalAnalysis.StandardType.GGTDAutomizer
import CFSG.Mathlib.GroupTheory.Coxeter.Matrix
import CFSG.Shared.LocalAnalysis.StandardType.GGNbrWeylTypeDefs

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly TableB
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

private theorem ggWTSD_recipeLinear_weylTypeW {d N p : ℕ} (hp : p.Prime) (hpN : p ∣ N - 1)
    (hN : ∃ m, N = 2 ^ m) (hd : 2 ≤ d) {Q : LargeEvenRawCont}
    (h : LargeEvenRecipeLinear d N Q) :
    LargeEvenRecipeLinear d N fun R _ I F => Q R I F ∧
      ∃ r, GGTorusLift p r R ∧ GGTorusWeylTypeW p r R I := by
  obtain ⟨K, _, _, hK, hQ⟩ := h
  obtain ⟨m, rfl⟩ := hN
  refine ⟨K, inferInstance, inferInstance, hK, hQ, ?_⟩
  have := charP_two_of_card hK
  have hpK : p ∣ Nat.card K - 1 := by rw [hK]; exact hpN
  have hK1 : 1 < Nat.card K := Finite.one_lt_card
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, pow_zero] at hK
      omega
    · exact h0
  have hp2 : p ≠ 2 := ne_two_of_dvd_two_pow_sub_one hm (hK ▸ hpK)
  have hI : ∀ φ ∈ LargeEvenMatConjImage (LargeEvenProjMk (LargeEvenSLGroup (Fin d) K)) Set.univ,
      MulAut.congr (TypeA.recipeEquiv d K) φ ∈ Set.range (conjAut d K) := fun _ hφ =>
    TypeA.congr_recipeEquiv_mem hφ
  rcases (show d ≤ 3 ∨ 4 ≤ d by omega) with hd3 | hd4
  · exact ⟨0, TableBF4.ggTorusLift_of_mulEquiv (TypeA.recipeEquiv d K)
        (TypeA.ggTorusLift_zero (TypeA.two_dvd_card_projectiveSL hd)),
      ggWTSA_ggTorusWeylTypeW_of_mulEquiv (TypeA.recipeEquiv d K) hI
        (fun L' _ _ ψ A hA =>
          absurd hA (not_ggTorusTBGroup_small hp hp2 hpK (by omega) hd3))⟩
  · exact ⟨d - 2, TableBF4.ggTorusLift_of_mulEquiv (TypeA.recipeEquiv d K)
        (TypeA.ggTorusLift_sub_two hp hpK (by omega) (slHasSections_of_four_le hp hpK hd4)),
      ggWTSA_ggTorusWeylTypeW_of_mulEquiv (TypeA.recipeEquiv d K) hI
        (ggWTSD_ggTorusWeylTypeW_PSL hp hpK hd4)⟩

private theorem ggWTSD_recipeOmegaPlus_weylTypeW
    {l n p : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hpn : p ∣ 2 ^ n - 1) (hl : 4 ≤ l) {Q : LargeEvenRawCont}
    (h : LargeEvenRecipeOmegaPlus l (2 ^ n) Q) :
    LargeEvenRecipeOmegaPlus l (2 ^ n) fun R _ I F =>
      Q R I F ∧ ∃ r, GGTorusLift p r R ∧ GGTorusWeylTypeW p r R I := by
  obtain ⟨K, _, _, hK, hQ⟩ := h
  have := charP_two_of_card hK
  have hpK : p ∣ Nat.card K - 1 := by rw [hK]; exact hpn
  have hp2 : p ≠ 2 := ne_two_of_dvd_two_pow_sub_one hn hpn
  obtain ⟨hZ, hcp⟩ := OrthNs.center_data_omegaPlus (K := K) hp hp2 (by omega : 3 ≤ l)
  exact ⟨K, inferInstance, inferInstance, hK, hQ, l,
    TableBSymp.ggTorusLift_omegaPlus hp hp2 hpK (by omega),
    ggTorusWeylTypeW_of_evenSignedPermEltSC hp hp2 (fun _ h => h) hZ hcp
      (fun k hk => by omega)
      (ggOrthEvenTorusInput_holds.1 K l p hl hp (Or.inl hpK))⟩

theorem ggNbrTableBWeylTypeSplitOn_typeD :
    GGNbrTableBWeylTypeSplitOn fun _ lab => lab.tag = .D := by
  rintro p hp hp2 ⟨tag, l, n⟩ hlab htag - hsp Q hQ
  dsimp only at htag
  subst htag
  have hn : 1 ≤ n := hlab.1
  have hl3 : 3 ≤ l := hlab.2
  dsimp only [CFSG.StandardType.LargeEvenRawDatum] at hQ ⊢
  split_ifs at hQ ⊢ with h3
  · exact ggWTSD_recipeLinear_weylTypeW (d := 4) (N := 2 ^ n) hp hsp.2.2 ⟨n, rfl⟩
      (by norm_num) hQ
  · exact ggWTSD_recipeOmegaPlus_weylTypeW hp hn hsp.2.2 (by omega) hQ

end CFSG.StandardType

end
