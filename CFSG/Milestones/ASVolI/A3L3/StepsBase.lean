module

public import CFSG.Milestones.ASVolI.A3L3.Defs
public import CFSG.Milestones.ASVolI.A3OddFacts
import CFSG.Mathlib.Algebra.Pointwise.Stabilizer
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.ASVolI

open scoped Pointwise

theorem burnsideA315y_relIndex_sup {X : Type} [Group X] [Finite X] {B S : Subgroup X}
    (hBodd : Odd (Nat.card ↥B)) (hS : IsPGroup 2 ↥S)
    (hperm : (B : Set X) * (S : Set X) = (S : Set X) * (B : Set X)) :
    B.relIndex (B ⊔ S) = Nat.card ↥S := by
  have hcard : Nat.card ↥(B ⊔ S) = Nat.card ↥B * Nat.card ↥S :=
    Quasithin.H.Tri.card_sup_eq_mul hperm (LocalAnalysis.UniquenessCase.UC22.uc22p2214_inf_eq_bot_of_odd hBodd hS)
  have h := Subgroup.relIndex_mul_card B (B ⊔ S)
  rw [inf_of_le_left le_sup_left, hcard] at h
  have hB0 : 0 < Nat.card ↥B := Nat.card_pos
  rw [mul_comm (Nat.card ↥B)] at h
  exact Nat.eq_of_mul_eq_mul_right hB0 h

theorem burnsideA315y_sup_solvable {X : Type} [Group X] [Finite X] {B S : Subgroup X}
    (hBab : IsMulCommutative ↥B) (hBodd : Odd (Nat.card ↥B)) (hS : IsPGroup 2 ↥S)
    (hperm : (B : Set X) * (S : Set X) = (S : Set X) * (B : Set X)) :
    Group.IsSolvable ↥(B ⊔ S) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hBle : B ≤ B ⊔ S := le_sup_left
  have hle : S ≤ B ⊔ S := le_sup_right
  have eA : ↥(B.subgroupOf (B ⊔ S)) ≃* ↥B := Subgroup.subgroupOfEquivOfLe hBle
  have eC : ↥(S.subgroupOf (B ⊔ S)) ≃* ↥S := Subgroup.subgroupOfEquivOfLe hle
  have : Group.IsNilpotent ↥B := inferInstance
  refine CFSG.GroupTheory.WielandtProduct.wielandt_coprime_product (B.subgroupOf (B ⊔ S))
    (S.subgroupOf (B ⊔ S)) (Group.nilpotent_of_mulEquiv eA.symm)
    ((hS.of_equiv eC.symm).isNilpotent) ?_ ?_
  · rw [Nat.card_congr eA.toEquiv, Nat.card_congr eC.toEquiv]
    obtain ⟨k, hk⟩ := hS.exists_card_eq
    rw [hk]
    exact (Nat.coprime_two_left.2 hBodd).symm.pow_right k
  · intro g
    have hg : (g : X) ∈ ((B ⊔ S : Subgroup X) : Set X) := g.2
    rw [coe_sup_eq_mul_of_mul_comm hperm] at hg
    obtain ⟨b, hb, s, hs, hbs⟩ := hg
    exact ⟨⟨b, hBle hb⟩, hb, ⟨s, hle hs⟩, hs, Subtype.ext hbs.symm⟩

theorem burnsideA315y_fitting : burnsideA315y_FittingStatement := by
  intro X _ _ B S hBab hBodd hS hperm
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set H : Subgroup X := B ⊔ S with hHdef
  have hBH : B ≤ H := le_sup_left
  have hSH : S ≤ H := le_sup_right
  have hsolv : Group.IsSolvable ↥H := burnsideA315y_sup_solvable hBab hBodd hS hperm
  by_cases hO : CFSG.pCore 2 ↥H = ⊥
  · right
    set F := CFSG.fittingSubgroup ↥H with hFdef
    have hFodd : Odd (Nat.card ↥F) := CGT.PushingUpLit.ThmOne.odd_card_fittingSubgroup_of_pCore_two_eq_bot hO
    have hNB : F.map H.subtype ≤ B := by
      refine Quasithin.H13.le_of_odd_of_le_sup hBodd hS hperm (Subgroup.map_subtype_le F)
        (hBH.trans (burnsideA315y_le_normalizer_map F)) ?_
      rw [Subgroup.card_map_of_injective H.subtype_injective]
      exact hFodd
    have hFB : F ≤ B.subgroupOf H := by
      intro x hx
      rw [Subgroup.mem_subgroupOf]
      exact hNB ⟨x, hx, rfl⟩
    have hBC : B.subgroupOf H ≤ Subgroup.centralizer (F : Set ↥H) := by
      intro b hb
      rw [Subgroup.mem_centralizer_iff]
      intro f hf
      have hf' : (f : X) ∈ B := hFB hf
      have hb' : (b : X) ∈ B := hb
      apply Subtype.ext
      have := congrArg Subtype.val (hBab.is_comm.comm (⟨f, hf'⟩ : ↥B) ⟨b, hb'⟩)
      simpa using this
    have hBF : B.subgroupOf H ≤ F :=
      hBC.trans (CFSG.centralizer_fittingSubgroup_le_fittingSubgroup_of_solvable hsolv)
    have hFeq : F = B.subgroupOf H := le_antisymm hFB hBF
    have : (B.subgroupOf H).Normal := hFeq ▸ CFSG.fittingSubgroup_normal
    exact hSH.trans (Subgroup.le_normalizer_of_normal_subgroupOf hBH)
  · left
    have hScard : Nat.card ↥(S.subgroupOf H) = Nat.card ↥S :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSH).toEquiv
    have hidx : (S.subgroupOf H).index = Nat.card ↥B := by
      have h1 := Subgroup.card_mul_index (S.subgroupOf H)
      have h2 : Nat.card ↥H = Nat.card ↥B * Nat.card ↥S :=
        Quasithin.H.Tri.card_sup_eq_mul hperm (LocalAnalysis.UniquenessCase.UC22.uc22p2214_inf_eq_bot_of_odd hBodd hS)
      rw [hScard, h2, mul_comm (Nat.card ↥B)] at h1
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
    have hSp : IsPGroup 2 ↥(S.subgroupOf H) :=
      hS.of_equiv (Subgroup.subgroupOfEquivOfLe hSH).symm
    have hnd : ¬ 2 ∣ (S.subgroupOf H).index := by
      rw [hidx]
      exact Nat.two_dvd_ne_zero.2 (Nat.odd_iff.1 hBodd)
    let P : Sylow 2 ↥H := hSp.toSylow hnd
    have hRP : CFSG.pCore 2 ↥H ≤ (P : Subgroup ↥H) := BenderSuzuki.External.hkt_pCore_le_sylow P
    refine ⟨(CFSG.pCore 2 ↥H).map H.subtype, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have : y ∈ S.subgroupOf H := by
        have := hRP hy
        rwa [IsPGroup.toSylow_coe] at this
      exact this
    · intro h
      rw [Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective] at h
      exact hO h
    · exact hBH.trans (burnsideA315y_le_normalizer_map _)
    · exact hSH.trans (burnsideA315y_le_normalizer_map _)

end CFSG.ASVolI
