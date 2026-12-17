module

public import CFSG.LocalAnalysis.RankThreeEvenClassification.CoreTransport
public import CFSG.Assembly.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

open CFSG.Open

namespace CFSG.RankThreeEvenClassification.Helpers

universe u v

@[expose] def IsSolvableNormalPrimeComplement {G : Type u} [Group G] (prime : ℕ)
    (subgroup : Subgroup G) : Prop :=
  subgroup.Normal ∧ Group.IsSolvable subgroup ∧ ¬prime ∣ Nat.card subgroup

@[expose] noncomputable def solvablePrimeComplementCore (G : Type u) [Group G] (prime : ℕ) :
    Subgroup G := sSup {subgroup : Subgroup G | IsSolvableNormalPrimeComplement prime subgroup}

theorem solvable_sup_of_normal {G : Type u} [Group G] (first second : Subgroup G)
    (hfirstNormal : first.Normal) (hsecondNormal : second.Normal)
    (hfirstSolvable : Group.IsSolvable first) (hsecondSolvable : Group.IsSolvable second) :
    Group.IsSolvable (first ⊔ second : Subgroup G) := by
  have : first.Normal := hfirstNormal
  have : second.Normal := hsecondNormal
  have : Group.IsSolvable first := hfirstSolvable
  have : Group.IsSolvable second := hsecondSolvable
  let equivalence := QuotientGroup.quotientInfEquivProdNormalizerQuotient first second
    (Subgroup.le_normalizer_of_normal : first ≤ Subgroup.normalizer (second : Set G))
  apply (Group.isSolvable_iff_subgroup_quotient (second.subgroupOf (first ⊔ second))).mpr
  constructor
  · let restriction := Subgroup.subgroupOfEquivOfLe (show second ≤ first ⊔ second from le_sup_right)
    exact Group.isSolvable_of_surjective (f := restriction.symm.toMonoidHom)
      restriction.symm.surjective
  · exact Group.isSolvable_of_surjective (f := equivalence.toMonoidHom) equivalence.surjective

theorem prime_not_dvd_card_sup_of_normal {G : Type u} [Group G]
    (prime : ℕ) (hprime : prime.Prime) (first second : Subgroup G)
    (hfirstNormal : first.Normal) (hsecondNormal : second.Normal)
    (hfirst : ¬prime ∣ Nat.card first) (hsecond : ¬prime ∣ Nat.card second) :
    ¬prime ∣ Nat.card (first ⊔ second : Subgroup G) := by
  have : first.Normal := hfirstNormal
  have : second.Normal := hsecondNormal
  let equivalence := QuotientGroup.quotientInfEquivProdNormalizerQuotient first second
    (Subgroup.le_normalizer_of_normal : first ≤ Subgroup.normalizer (second : Set G))
  have hquotientCard : Nat.card ((first ⊔ second : Subgroup G) ⧸
      second.subgroupOf (first ⊔ second)) ∣
      Nat.card first := by
    rw [← Nat.card_congr equivalence.toEquiv]
    exact Subgroup.card_quotient_dvd_card _
  have hsectionCard : Nat.card (second.subgroupOf (first ⊔ second)) = Nat.card second :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show second ≤ first ⊔ second from
      le_sup_right)).toEquiv
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (second.subgroupOf (first ⊔ second)),
    hsectionCard, hprime.dvd_mul]
  exact fun hdiv => hdiv.elim (fun hquotient => hfirst (hquotient.trans hquotientCard)) hsecond

theorem solvableNormalPrimeComplement_sup {G : Type u} [Group G]
    (prime : ℕ) (hprime : prime.Prime) (first second : Subgroup G)
    (hfirst : IsSolvableNormalPrimeComplement prime first)
    (hsecond : IsSolvableNormalPrimeComplement prime second) :
    IsSolvableNormalPrimeComplement prime (first ⊔ second) := by
  have : first.Normal := hfirst.1
  have : second.Normal := hsecond.1
  exact ⟨inferInstance, solvable_sup_of_normal first second hfirst.1 hsecond.1 hfirst.2.1 hsecond.2.1,
    prime_not_dvd_card_sup_of_normal prime hprime first second hfirst.1 hsecond.1
      hfirst.2.2 hsecond.2.2⟩

theorem solvableNormalPrimeComplement_bot {G : Type u} [Group G]
    (prime : ℕ) (hprime : prime.Prime) :
    IsSolvableNormalPrimeComplement prime (⊥ : Subgroup G) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  simpa only [Subgroup.card_bot] using hprime.not_dvd_one

theorem solvablePrimeComplementCore_properties (G : Type u) [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) :
    IsSolvableNormalPrimeComplement prime (solvablePrimeComplementCore G prime) := by
  obtain ⟨maximalSubgroup, _, hmaximal⟩ := Finite.exists_le_maximal
    (solvableNormalPrimeComplement_bot (G := G) prime hprime)
  have hgreatest : ∀ subgroup : Subgroup G, IsSolvableNormalPrimeComplement prime subgroup →
      subgroup ≤ maximalSubgroup := by
    intro subgroup hsubgroup
    have heq := hmaximal.eq_of_le
      (solvableNormalPrimeComplement_sup prime hprime maximalSubgroup subgroup
        hmaximal.1 hsubgroup) le_sup_left
    exact heq.symm ▸ le_sup_right
  have heq : solvablePrimeComplementCore G prime = maximalSubgroup := by
    apply le_antisymm (sSup_le hgreatest)
    exact le_sSup hmaximal.1
  exact heq.symm ▸ hmaximal.1

theorem le_solvablePrimeComplementCore {G : Type u} [Group G]
    (prime : ℕ) (subgroup : Subgroup G) (hnormal : subgroup.Normal)
    (hsolvable : Group.IsSolvable subgroup) (hprimeComplement : ¬prime ∣ Nat.card subgroup) :
    subgroup ≤ solvablePrimeComplementCore G prime := by
  exact le_sSup ⟨hnormal, hsolvable, hprimeComplement⟩

theorem solvablePrimeComplementCore_map_le {G : Type u} {otherGroup : Type v}
    [Group G] [Group otherGroup] [Finite G] (prime : ℕ) (hprime : prime.Prime)
    (equivalence : G ≃* otherGroup) :
    (solvablePrimeComplementCore G prime).map equivalence.toMonoidHom ≤
      solvablePrimeComplementCore otherGroup prime := by
  obtain ⟨hnormal, hsolvable, hprimeComplement⟩ := solvablePrimeComplementCore_properties G prime hprime
  have : Group.IsSolvable (solvablePrimeComplementCore G prime) := hsolvable
  apply le_solvablePrimeComplementCore prime
  · exact hnormal.map equivalence.toMonoidHom equivalence.surjective
  · exact Group.isSolvable_of_surjective
      (f := (equivalence.subgroupMap (solvablePrimeComplementCore G prime)).toMonoidHom)
      (equivalence.subgroupMap (solvablePrimeComplementCore G prime)).surjective
  · simpa only [Subgroup.card_map_of_injective (f := equivalence.toMonoidHom)
      equivalence.injective] using hprimeComplement

theorem solvablePrimeComplementCore_map_equiv {G : Type u} {otherGroup : Type v}
    [Group G] [Group otherGroup] [Finite G] [Finite otherGroup]
    (prime : ℕ) (hprime : prime.Prime) (equivalence : G ≃* otherGroup) :
    (solvablePrimeComplementCore G prime).map equivalence.toMonoidHom =
      solvablePrimeComplementCore otherGroup prime := by
  apply le_antisymm (solvablePrimeComplementCore_map_le prime hprime equivalence)
  apply (Subgroup.map_le_map_iff_of_injective
    (f := equivalence.symm.toMonoidHom) equivalence.symm.injective).mp
  rw [map_symm_map_mulEquiv]
  exact solvablePrimeComplementCore_map_le prime hprime equivalence.symm

theorem solvablePrimeComplementCore_characteristic (G : Type u) [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) : (solvablePrimeComplementCore G prime).Characteristic := by
  apply Subgroup.characteristic_iff_map_eq.mpr
  intro equivalence
  exact solvablePrimeComplementCore_map_equiv prime hprime equivalence

theorem solvablePrimeComplementCore_eq_bot_of_simple (G : Type u) [Group G] [Finite G]
    [IsSimpleGroup G] (hnonab : ∃ first second : G, first * second ≠ second * first)
    (prime : ℕ) (hprime : prime.Prime) : solvablePrimeComplementCore G prime = ⊥ := by
  obtain ⟨hnormal, hsolvable, _⟩ := solvablePrimeComplementCore_properties G prime hprime
  rcases hnormal.eq_bot_or_eq_top with hbot | htop
  · exact hbot
  · have : Group.IsSolvable (solvablePrimeComplementCore G prime) := hsolvable
    have hgroupSolvable : Group.IsSolvable G := by
      have : Group.IsSolvable (⊤ : Subgroup G) := htop ▸ hsolvable
      exact Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := G)).toMonoidHom)
        (Subgroup.topEquiv (G := G)).surjective
    obtain ⟨first, second, hne⟩ := hnonab
    exact False.elim (hne (IsSimpleGroup.comm_iff_isSolvable.mpr hgroupSolvable first second))

end CFSG.RankThreeEvenClassification.Helpers

end

namespace CFSG.RankThree.PartOne.Sec9A
open CFSG
open CFSG.Assembly

public theorem evenRank_subgroup_le {G : Type*} [Group G] [Finite G] (K : Subgroup G) :
    evenRank K ≤ evenRank G := by
  apply csSup_le'
  rintro _ ⟨p, X, hp, hp2, ⟨P, hP, hP2, rfl⟩, rfl⟩
  refine ((CFSG.RankThreeEvenClassification.Helpers.pRank_le_map_of_injective p hp K.subtype
    K.subtype_injective (Subgroup.normalizer (P : Set K))).trans
      (CFSG.RankThreeEvenClassification.Helpers.pRank_mono p hp
        (Subgroup.le_normalizer_map K.subtype))).trans
    (CFSG.RankThreeEvenClassification.Helpers.pRank_le_evenRank p hp hp2 _
      ⟨P.map K.subtype, fun h => hP ((Subgroup.map_eq_bot_iff_of_injective P
        K.subtype_injective).mp h), hP2.map _, rfl⟩)

end CFSG.RankThree.PartOne.Sec9A

namespace CFSG.RankThree.PartTwo.Sec17.Proof17Res11
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem mem_zpowers_of_commute_of_pRank {K : Subgroup G} (hK : CFSG.Open.pRank 3 K ≤ 1)
    {x z : G} (hxK : x ∈ K) (hzK : z ∈ K) (hx3 : x ^ 3 = 1) (hz3 : z ^ 3 = 1) (hz1 : z ≠ 1)
    (hxz : x * z = z * x) : x ∈ Subgroup.zpowers z := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hZ : CFSG.Assembly.IsElemAbelian 3 (Subgroup.zpowers z) := by
    refine ⟨inferInstance, fun y hy => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz3, one_zpow]
  have hE := LocalAnalysis.GLTheoremA.rk2_isElemAbelian_sup_zpowers hZ hx3 fun e he => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp he
    exact ((Commute.zpow_left hxz.symm k).eq)
  have hcard := Sec18.card_le_three_of_pRank_le_one189 hK
    (sup_le (Subgroup.zpowers_le.mpr hzK) (Subgroup.zpowers_le.mpr hxK)) hE
  have hord : orderOf z = 3 := orderOf_eq_prime hz3 hz1
  have heq : Subgroup.zpowers z = Subgroup.zpowers z ⊔ Subgroup.zpowers x :=
    Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [Nat.card_zpowers, hord]; exact hcard)
  rw [heq]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)

end CFSG.RankThree.PartTwo.Sec17.Proof17Res11
