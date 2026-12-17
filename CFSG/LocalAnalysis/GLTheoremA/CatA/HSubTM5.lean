module

public import CFSG.LocalAnalysis.GLTheoremA.PartI.LevelLieU3
public import CFSG.LocalAnalysis.GLTheoremA.CatA.HSubTGen
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.GLTheoremA.HSubT

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA.CatB.U52Layer CFSG.LocalAnalysis.GLTheoremA.LevelLieU
open scoped commutatorElement

theorem center_eq_bot_of_simple_not_comm {G : Type} [Group G] (K : Subgroup G)
    [IsSimpleGroup ↥K] (hnc : ¬ IsMulCommutative ↥K) : Subgroup.center ↥K = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center ↥K) with h | h
  · exact h
  · exfalso
    apply hnc
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha : a ∈ Subgroup.center ↥K := by
      rw [h]
      exact Subgroup.mem_top a
    exact (Subgroup.mem_center_iff.1 ha b).symm

theorem comp_yM5_catalog {L : Subgroup M5}
    (hL : CFSG.Open.IsComponentOf L (Subgroup.centralizer ({yM5} : Set M5))) :
    catalogIs (↥L ⧸ Subgroup.center ↥L) CFSG.LocalAnalysis.GLTheoremA.S9.isU4two := by
  obtain ⟨Kb, hKbC, hsup, -, hsimp, hnc, -, hcat⟩ := m5_u4_layer
  have hLK : L ≤ Kb := by
    calc L = ⁅L, L⁆ := (QuasithinUnique.L246C127.MAbs.comm_eq_self hL.2.2).symm
      _ ≤ ⁅Subgroup.centralizer ({yM5} : Set M5), Subgroup.centralizer ({yM5} : Set M5)⁆ :=
          Subgroup.commutator_mono hL.1 hL.1
      _ ≤ Kb := commutator_centralizer_le Kb hKbC hsup
  have hsub : CFSG.Open.IsSubnormal L Kb := by
    have h := CFSG.Open.IsSubnormal.inf_of_le hL.2.1 hKbC
    rwa [inf_eq_left.mpr hLK] at h
  rcases CFSG.Open.IsSubnormal.eq_bot_or_eq_of_isSimpleGroup hsub hsimp with h | h
  · exfalso
    have := hL.2.2.2
    have hnt : Nontrivial ↥L := (QuotientGroup.mk'_surjective (Subgroup.center ↥L)).nontrivial
    exact ((Subgroup.nontrivial_iff_ne_bot L).mp hnt) h
  · rw [h]
    have := hsimp
    have hZ := center_eq_bot_of_simple_not_comm Kb hnc
    let e : ↥Kb ⧸ Subgroup.center ↥Kb ≃* ↥Kb :=
      (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
    exact I2018.catalogIs_congr' e.symm hcat

theorem M5_nontrivial : Nontrivial M5 := by
  obtain ⟨Kb, -, -, -, hsimp, -, -, -⟩ := m5_u4_layer
  have := hsimp
  obtain ⟨x, y, hxy⟩ := exists_pair_ne ↥Kb
  exact ⟨⟨(x : M5), (y : M5), fun h => hxy (Subtype.ext h)⟩⟩

theorem M5_comp {s : M5} (hs3 : s ^ 3 = 1) (hs1 : s ≠ 1) {L : Subgroup M5}
    (hL : CFSG.Open.IsComponentOf L (Subgroup.centralizer ({s} : Set M5))) :
    catalogIs (↥L ⧸ Subgroup.center ↥L) CFSG.LocalAnalysis.GLTheoremA.S9.isU4two := by
  have hyside : ∀ (τ : M5 ≃* M5), τ s = yM5 ∨ τ s = yM5⁻¹ →
      catalogIs (↥L ⧸ Subgroup.center ↥L) CFSG.LocalAnalysis.GLTheoremA.S9.isU4two := by
    intro τ hτ
    have hLy : CFSG.Open.IsComponentOf (L.map (τ : M5 →* M5))
        (Subgroup.centralizer ({yM5} : Set M5)) := by
      have h := isComponentOf_map_mulEquiv hL τ
      rw [t1428_map_centralizer] at h
      rcases hτ with hτ | hτ
      · rw [hτ] at h
        exact h
      · rw [hτ, centralizer_inv_eq] at h
        exact h
    let eL : ↥L ≃* ↥(L.map (τ : M5 →* M5)) :=
      Subgroup.equivMapOfInjective L (τ : M5 →* M5) τ.injective
    let eQ : (↥L ⧸ Subgroup.center ↥L) ≃* (↥(L.map (τ : M5 →* M5)) ⧸
        Subgroup.center ↥(L.map (τ : M5 →* M5))) :=
      QuotientGroup.congr (Subgroup.center ↥L) (Subgroup.center ↥(L.map (τ : M5 →* M5))) eL
        (Subgroup.map_center_eq eL)
    exact I2018.catalogIs_congr' eQ.symm (comp_yM5_catalog hLy)
  rcases normal_form s hs3 with h1 | ⟨τ, hτ⟩ | ⟨τ, d, hd, hcnt⟩
  · exact absurd h1 hs1
  · exact hyside τ hτ
  · exfalso
    have h := isComponentOf_map_mulEquiv hL τ
    rw [t1428_map_centralizer] at h
    exact not_isComponentOf_of_solvable (centralizer_diag_solvable (τ s) d hd hcnt) h

end CFSG.LocalAnalysis.GLTheoremA.HSubT

end
