module

public import CFSG.LocalAnalysis.ComponentInitial.DiagonalComponent
import CFSG.Mathlib.Algebra.Group.Commutator

public section

namespace CFSG.LocalAnalysis.ComponentInitial

open Subgroup
open scoped commutatorElement

variable {H : Type*} [Group H] [Finite H]

omit [Finite H] in
theorem not_le_of_isComponent_of_isSolvable {K R : Subgroup H} (hK : CFSG.IsComponent K)
    (hR : Group.IsSolvable R) : ¬ K ≤ R := by
  intro hKR
  have : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective hKR)
  have : Nontrivial K := CFSG.LocalCores.isQuasisimple_nontrivial hK.1
  have : Group.IsPerfect K := hK.1.1
  exact Group.IsPerfect.not_isSolvable (G := K) ‹_›

theorem isPComponent_of_isComponent_of_not_le (p : ℕ) {K : Subgroup H} (hK : CFSG.IsComponent K)
    (hKR : ¬ K ≤ CFSG.pPrimeCore p H) : CFSG.IsPComponent p K := by
  set R := CFSG.pPrimeCore p H with hRdef
  have hKq := assembly_isQuasisimple_of_isComponent hK
  have hKRc : (R.subgroupOf K) ≤ center K := by
    rcases LocalCores.quasisimple_normal_subgroups hK.1 ((CFSG.pPrimeCore_normal (p := p) (G := H)).subgroupOf K) with
      h | h
    · exact absurd (fun k hk => (Subgroup.mem_subgroupOf.1
        (h ▸ Subgroup.mem_top (⟨k, hk⟩ : K)) : (k : H) ∈ R)) hKR
    · exact h
  refine ⟨K.map (QuotientGroup.mk' R), component_quotient_image hK hKR, hK.2, rfl, ?_⟩
  intro D hDK _ hDmap
  apply (lt_iff_le_not_ge.1 hDK).2
  have hdecomp : ∀ k ∈ K, ∃ d ∈ D, ∃ z ∈ K, z ∈ R ∧ d * z = k ∧ ∀ y ∈ K, Commute z y := by
    intro k hk
    obtain ⟨d, hd, hdk⟩ : QuotientGroup.mk' R k ∈ D.map (QuotientGroup.mk' R) :=
      hDmap ▸ ⟨k, hk, rfl⟩
    have hz : d⁻¹ * k ∈ R := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      change (QuotientGroup.mk' R d)⁻¹ * QuotientGroup.mk' R k = 1
      rw [hdk, inv_mul_cancel]
    have hzK : d⁻¹ * k ∈ K := mul_mem (inv_mem (hDK.le hd)) hk
    have hzc : (⟨d⁻¹ * k, hzK⟩ : K) ∈ center K := hKRc (Subgroup.mem_subgroupOf.2 hz)
    refine ⟨d, hd, d⁻¹ * k, hzK, hz, mul_inv_cancel_left d k, fun y hy => ?_⟩
    exact (congrArg Subtype.val (mem_center_iff.1 hzc ⟨y, hy⟩)).symm
  rw [← StandardType.commutator_self_eq_of_isQuasisimple hKq, commutator_le]
  intro k₁ hk₁ k₂ hk₂
  obtain ⟨d₁, hd₁, z₁, hz₁K, -, rfl, hz₁⟩ := hdecomp k₁ hk₁
  obtain ⟨d₂, hd₂, z₂, hz₂K, -, rfl, hz₂⟩ := hdecomp k₂ hk₂
  rw [commutatorElement_mul_mul (hz₁ _ (hDK.le hd₂)) (hz₁ _ hz₂K)
    (hz₂ _ (hDK.le hd₁))]
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem hd₁ hd₂) (inv_mem hd₁)) (inv_mem hd₂)

theorem solvable_prime_core_ordinary_components (p : ℕ) (_hp : p.Prime)
    (hR : Group.IsSolvable (CFSG.pPrimeCore p H)) :
    (∀ K : Subgroup H, CFSG.IsComponent K → CFSG.IsPComponent p K) ∧
      CFSG.layer H ≤ CFSG.pLayer H p ∧
      ((∀ L : Subgroup H, CFSG.IsPComponent p L → CFSG.IsComponent L) →
        CFSG.layer H = CFSG.pLayer H p) := by
  have hcomp : ∀ K : Subgroup H, CFSG.IsComponent K → CFSG.IsPComponent p K := fun K hK =>
    isPComponent_of_isComponent_of_not_le p hK (not_le_of_isComponent_of_isSolvable hK hR)
  have hle : CFSG.layer H ≤ CFSG.pLayer H p := sSup_le_sSup fun K hK => hcomp K hK
  exact ⟨hcomp, hle, fun h => le_antisymm hle (sSup_le_sSup fun L hL => h L hL)⟩

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.StandardType

public theorem nsRG_isPComponent_subgroupOf {G : Type} [Group G] [Finite G]
    {p : ℕ} {K H : Subgroup G} (hp : p.Prime)
    (hcomp : CFSG.Assembly.IsComponentOf K H) (hpK : p ∣ Nat.card ↥K) :
    CFSG.IsPComponent p (K.subgroupOf H) := by
  have : Fact p.Prime := ⟨hp⟩
  have hKH : K ≤ H := hcomp.1
  have hKn : CFSG.IsComponent (K.subgroupOf H) :=
    (CFSG.LocalAnalysis.ComponentInitial.isComponentOf_iff_isComponent_subgroupOf hKH).1 hcomp
  have hnot : ¬ (K.subgroupOf H) ≤ CFSG.pPrimeCore p ↥H := by
    intro hle
    have hdvd1 : p ∣ Nat.card ↥(K.subgroupOf H) := by
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv]
    have hdvd2 : Nat.card ↥(K.subgroupOf H) ∣ Nat.card ↥(CFSG.pPrimeCore p ↥H) :=
      Subgroup.card_dvd_of_le hle
    have hpd : p ∣ Nat.card ↥(CFSG.pPrimeCore p ↥H) := hdvd1.trans hdvd2
    exact (hp.coprime_iff_not_dvd.mp (CFSG.pPrimeCore_coprime_card (p := p) (G := ↥H))) hpd
  exact CFSG.LocalAnalysis.ComponentInitial.isPComponent_of_isComponent_of_not_le p hKn hnot

end CFSG.StandardType

namespace CFSG.LocalAnalysis.ComponentInitial
open Subgroup

public theorem not_isComponent_of_isCharacteristicP_two {H : Type*} [Group H] [Finite H]
    (hchar : CFSG.IsCharacteristicP 2 H) (K : Subgroup H) : ¬ CFSG.IsComponent K := by
  intro hK
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsolv : Group.IsSolvable (CFSG.pCore 2 H) := by
    have := (CFSG.pCore_isPGroup (p := 2) (G := H)).isNilpotent
    infer_instance
  rcases component_normal_subgroup hK (CFSG.pCore_normal (p := 2) (G := H)) with h1 | h1
  · exact not_le_of_isComponent_of_isSolvable hK hsolv h1
  · exact not_le_of_isComponent_of_isSolvable hK hsolv
      ((commutator_eq_bot_iff_le_centralizer.1 h1).trans hchar)

end CFSG.LocalAnalysis.ComponentInitial
