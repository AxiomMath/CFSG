module

public import CFSG.LocalAnalysis.RankThreeTheoremC.GL83SmallRank627WreathR
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

open CFSG.Open CFSG.RankThreeCoreUniqueness.Helpers Subgroup

variable {G : Type} [Group G] [Finite G]

local notation "W₃" => Multiplicative (ZMod 3) ≀ᵣ Multiplicative (ZMod 3)

theorem exists_noncyclic_le_of_twentySeven_le_card (hS : Setting G) (hU0 : FullCoreLocal G)
    {P : Sylow 3 G} {M : Subgroup G} (hsit : SmallRankSituation G 3 P M)
    (e : (P : Subgroup G) ≃* W₃) {Y : Subgroup G} (hYP : Y ≤ (P : Subgroup G))
    (hY : 27 ≤ Nat.card Y) :
    ∃ R : Subgroup G, R ≤ Y ∧ IsPGroup 3 R ∧ ¬ IsCyclic R ∧ rankThreeGamma 1 3 R ≤ M := by
  obtain ⟨V, hVP, hV, hVc⟩ := wreathR_exists_isElemAbelian_card_twentySeven e
  have hPc : Nat.card (P : Subgroup G) = 81 := wreathR_card_eq_eighty_one e
  have hYP' := Subgroup.relIndex_mul_card (H := Y) (K := (P : Subgroup G))
  rw [inf_eq_left.mpr hYP, hPc] at hYP'
  have hYr : Y.relIndex P ≤ 3 := by
    by_contra hlt
    push Not at hlt
    nlinarith
  have hVP' := Subgroup.relIndex_mul_card (H := V) (K := (P : Subgroup G))
  rw [inf_eq_left.mpr hVP, hVc, hPc] at hVP'
  have hVr : V.relIndex P = 3 := by omega
  have hRP : V ⊓ Y ≤ P := inf_le_left.trans hVP
  have hRc := Subgroup.relIndex_mul_card (H := V ⊓ Y) (K := (P : Subgroup G))
  rw [inf_eq_left.mpr hRP, hPc] at hRc
  have hRr : (V ⊓ Y).relIndex P ≤ 9 :=
    (Subgroup.relIndex_inf_le (H := V) (K := Y) (L := (P : Subgroup G))).trans
      (by rw [hVr]; omega)
  have hR9 : 9 ≤ Nat.card (V ⊓ Y : Subgroup G) := by
    by_contra hlt
    push Not at hlt
    nlinarith
  refine ⟨V ⊓ Y, inf_le_right, (P.isPGroup).to_le hRP, ?_, ?_⟩
  ·
    intro hcyclic
    obtain ⟨c, hc⟩ := hcyclic.exists_generator
    have hdvd : Nat.card (V ⊓ Y : Subgroup G) ∣ 3 := by
      rw [← orderOf_eq_card_of_forall_mem_zpowers hc]
      exact orderOf_dvd_of_pow_eq_one (Subtype.ext (hV.2 c (mem_inf.mp c.2).1))
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  · exact gamma_one_le_of_forall_centralizer_le hS hU0 hsit.mem_sigmaA hsit.isCoreMaxLocal hRP
      fun y hy hy1 _ => wreathR_centralizer_le hS hsit hVP hV hVc (mem_inf.mp hy).1 hy1

end CFSG.LocalAnalysis.RankThreeTheoremC
