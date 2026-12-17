module

public import CFSG.Open.StatedZModTwo
public import CFSG.Blueprint.SourceClassicalTransport
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Monster.B.Fischer.Fi22Order
public import CFSG.Quasithin.Background.A3StructureDefs
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.Quasithin.H13.L829N

open scoped MatrixGroups

noncomputable def s9g2_sl32EquivGL : SL(3, ZMod 2) ≃* GL (Fin 3) (ZMod 2) :=
  (MonoidHom.ofInjective (Matrix.SpecialLinearGroup.toGL_injective (n := Fin 3) (R := ZMod 2))).trans
    ((MulEquiv.subgroupCongr ((CFSG.Open.StatedAPI.statedSL_eq_range_toGL 3 (ZMod 2)).symm.trans
      (CFSG.Open.StatedAPI.statedSL_eq_top_of_card_two (Nat.card_zmod 2) 3))).trans
      Subgroup.topEquiv)

noncomputable def s9g2_statedProjEquivGL (K : Type) [Field K] (hK : Nat.card K = 2) :
    CFSG.Open.StatedProj (CFSG.Open.StatedSL 3 K) ≃* GL (Fin 3) K :=
  (QuotientGroup.quotientMulEquivOfEq (by
      rw [CFSG.Open.StatedAPI.statedScalars_eq_bot_of_card_two hK (Fin 3), Subgroup.bot_subgroupOf])
    |>.trans QuotientGroup.quotientBot).trans
  ((MulEquiv.subgroupCongr (CFSG.Open.StatedAPI.statedSL_eq_top_of_card_two hK 3)).trans
    Subgroup.topEquiv)

noncomputable def s9g2_glEquivZModTwo (K : Type) [Field K] (hK : Nat.card K = 2) :
    GL (Fin 3) K ≃* GL (Fin 3) (ZMod 2) := by
  classical
  haveI : Finite K := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hK
  exact Units.mapEquiv (RingEquiv.mapMatrix (ZMod.ringEquivOfPrime K Nat.prime_two hcard).symm).toMulEquiv

theorem s9g2_isParabolic_subgroupOf {Y : Type} [Group Y] {L Q : Subgroup Y}
    (hQ : CFSG.Quasithin.IsParabolic2 L Q) :
    CFSG.Quasithin.IsParabolic2 (⊤ : Subgroup ↥L) (Q.subgroupOf L) := by
  obtain ⟨hQL, S, hS, hN⟩ := hQ
  refine ⟨le_top, S.subgroupOf L, ⟨le_top, ?_, ?_⟩, ?_⟩
  · exact hS.2.1.comap_of_injective L.subtype Subtype.val_injective
  · have h := hS.2.2
    change ¬ 2 ∣ (S.subgroupOf L).index at h
    change ¬ 2 ∣ (S.subgroupOf L).relIndex ⊤
    rwa [Subgroup.relIndex_top_right]
  · intro x hx
    have hxN : x ∈ Subgroup.normalizer ((S.subgroupOf L : Subgroup ↥L) : Set ↥L) :=
      (Subgroup.mem_inf.mp hx).2
    rw [Subgroup.mem_normalizer_iff] at hxN
    have hxS : (x : Y) ∈ Subgroup.normalizer (S : Set Y) := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      by_cases hh : h ∈ L
      · have h1 := hxN ⟨h, hh⟩
        simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at h1
        exact h1
      · constructor
        · intro hhS
          exact absurd (hS.1 hhS) hh
        · intro hxhS
          exfalso
          apply hh
          have hmem : (x : Y) * h * (x : Y)⁻¹ ∈ L := hS.1 hxhS
          have e : h = (x : Y)⁻¹ * ((x : Y) * h * (x : Y)⁻¹) * (x : Y) := by group
          rw [e]
          exact L.mul_mem (L.mul_mem (L.inv_mem x.2) hmem) x.2
    have hxQ : (x : Y) ∈ Q := hN (Subgroup.mem_inf.mpr ⟨x.2, hxS⟩)
    exact Subgroup.mem_subgroupOf.mpr hxQ

theorem s9g2_maxParabolic_subgroup {Y : Type} [Group Y] {L : Subgroup Y} {R : Subgroup ↥L}
    (hR : CFSG.Quasithin.IsMaxParabolic2 (⊤ : Subgroup ↥L) R) :
    CFSG.Quasithin.IsMaxParabolic2 L (R.map L.subtype) := by
  obtain ⟨hR1, hRne, hRmax⟩ := hR
  have hPL : R.map L.subtype ≤ L := Subgroup.map_subtype_le R
  refine ⟨?_, ?_, ?_⟩
  ·
    obtain ⟨-, S_L, hS_L, hN_L⟩ := hR1
    refine ⟨hPL, S_L.map L.subtype, ⟨Subgroup.map_subtype_le S_L, hS_L.2.1.map L.subtype, ?_⟩, ?_⟩
    · rw [EvenSporadicStandard.TwoFi22.DS81.Reifart.subgroupOf_map_subtype_eq]
      have h := hS_L.2.2
      change ¬ 2 ∣ S_L.relIndex ⊤ at h
      rwa [Subgroup.relIndex_top_right] at h
    · intro y hy
      obtain ⟨hyL, hyN⟩ := Subgroup.mem_inf.mp hy
      have hyN' : y ∈ Subgroup.normalizer ((S_L.map L.subtype : Subgroup Y) : Set Y) := hyN
      rw [Subgroup.mem_normalizer_iff] at hyN'
      have hxN : (⟨y, hyL⟩ : ↥L) ∈ Subgroup.normalizer ((S_L : Subgroup ↥L) : Set ↥L) := by
        rw [Subgroup.mem_normalizer_iff]
        intro a
        have h1 := hyN' (a : Y)
        have e : y * (a : Y) * y⁻¹ = ((⟨y, hyL⟩ * a * (⟨y, hyL⟩ : ↥L)⁻¹ : ↥L) : Y) := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [e] at h1
        simp only [EvenSporadicStandard.TwoFi22.DS81.mem_map_subtype_iff] at h1
        exact h1
      have hxR := hN_L (Subgroup.mem_inf.mpr ⟨Subgroup.mem_top _, hxN⟩)
      exact (EvenSporadicStandard.TwoFi22.DS81.mem_map_subtype_iff _).mpr hxR
  ·
    intro h
    apply hRne
    ext x
    simp only [Subgroup.mem_top, iff_true]
    rw [← EvenSporadicStandard.TwoFi22.DS81.mem_map_subtype_iff, h]
    exact x.2
  ·
    intro Q hQ hQne hPQ
    have hQL : Q ≤ L := hQ.1
    have hQ_L := s9g2_isParabolic_subgroupOf hQ
    have hne_L : Q.subgroupOf L ≠ ⊤ := by
      intro h
      apply hQne
      apply le_antisymm hQL
      intro y hy
      have hmem : (⟨y, hy⟩ : ↥L) ∈ Q.subgroupOf L := by
        rw [h]
        exact Subgroup.mem_top _
      exact Subgroup.mem_subgroupOf.mp hmem
    have hRle : R ≤ Q.subgroupOf L := fun r hr =>
      Subgroup.mem_subgroupOf.mpr (hPQ ((EvenSporadicStandard.TwoFi22.DS81.mem_map_subtype_iff r).mpr hr))
    have hQR : Q.subgroupOf L = R := hRmax (Q.subgroupOf L) hQ_L hne_L hRle
    calc Q = (Q.subgroupOf L).map L.subtype := (map_subgroupOf_subtype hQL).symm
      _ = R.map L.subtype := by rw [hQR]

end CFSG.Quasithin.H13.L829N
