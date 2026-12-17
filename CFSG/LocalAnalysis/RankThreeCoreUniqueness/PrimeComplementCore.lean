module

public import CFSG.LocalAnalysis.RankThreeCoreUniqueness.SignalizerBaer

public section

open CFSG.Open
open CFSG.Open

namespace CFSG.RankThreeCoreUniqueness.Helpers

@[expose] def primeComplementCore {G : Type*} [Group G] (prime : ℕ) : Subgroup G :=
  sSup {subgroup : Subgroup G | subgroup.Normal ∧ prime.Coprime (Nat.card subgroup)}

theorem normal_coprime_sup_coprime
    {G : Type*} [Group G] [Finite G] (prime : ℕ)
    (firstGroup secondGroup : Subgroup G) (hsecondNormal : secondGroup.Normal)
    (hfirst : prime.Coprime (Nat.card firstGroup))
    (hsecond : prime.Coprime (Nat.card secondGroup)) :
    prime.Coprime (Nat.card (firstGroup ⊔ secondGroup : Subgroup G)) := by
  let : secondGroup.Normal := hsecondNormal
  have hcard := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) secondGroup
    (firstGroup ⊔ secondGroup) bot_le le_sup_right
  rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left,
    Subgroup.relIndex_sup_right] at hcard
  rw [← hcard]
  exact hsecond.mul_right (hfirst.of_dvd_right (secondGroup.relIndex_dvd_card firstGroup))

instance primeComplementCore_normal
    {G : Type*} [Group G] (prime : ℕ) : (primeComplementCore (G := G) prime).Normal := by
  exact Subgroup.sSup_normal _ (fun _ hsubgroup => hsubgroup.1)

theorem normal_coprime_le_primeComplementCore
    {G : Type*} [Group G] (prime : ℕ) (subgroup : Subgroup G)
    (hnormal : subgroup.Normal) (hcoprime : prime.Coprime (Nat.card subgroup)) :
    subgroup ≤ primeComplementCore prime :=
  le_sSup ⟨hnormal, hcoprime⟩

theorem primeComplementCore_coprime
    {G : Type*} [Group G] [Finite G] (prime : ℕ) :
    prime.Coprime (Nat.card (primeComplementCore (G := G) prime)) := by
  classical
  have hbottom : (⊥ : Subgroup G).Normal ∧ prime.Coprime (Nat.card (⊥ : Subgroup G)) :=
    ⟨by infer_instance, by
      rw [Subgroup.card_bot]
      exact Nat.coprime_one_right prime⟩
  obtain ⟨maximalGroup, _, hmaximal⟩ := Finite.exists_le_maximal
    (p := fun subgroup : Subgroup G => subgroup.Normal ∧ prime.Coprime (Nat.card subgroup))
    hbottom
  have hcontains (subgroup : Subgroup G) (hnormal : subgroup.Normal)
      (hcoprime : prime.Coprime (Nat.card subgroup)) : subgroup ≤ maximalGroup := by
    let : subgroup.Normal := hnormal
    let : maximalGroup.Normal := hmaximal.prop.1
    have hsupProperty : (subgroup ⊔ maximalGroup : Subgroup G).Normal ∧
        prime.Coprime (Nat.card (subgroup ⊔ maximalGroup : Subgroup G)) :=
      ⟨by infer_instance, normal_coprime_sup_coprime prime subgroup maximalGroup
        hmaximal.prop.1 hcoprime hmaximal.prop.2⟩
    have hequal := hmaximal.eq_of_le hsupProperty le_sup_right
    exact le_sup_left.trans (le_of_eq hequal.symm)
  have hequal : primeComplementCore prime = maximalGroup := by
    apply le_antisymm
    · apply sSup_le
      rintro subgroup ⟨hnormal, hcoprime⟩
      exact hcontains subgroup hnormal hcoprime
    · exact normal_coprime_le_primeComplementCore prime maximalGroup
        hmaximal.prop.1 hmaximal.prop.2
  rw [hequal]
  exact hmaximal.prop.2

theorem primeComplementCore_characteristic
    {G : Type*} [Group G] (prime : ℕ) :
    (primeComplementCore (G := G) prime).Characteristic := by
  apply Subgroup.characteristic_iff_map_le.mpr
  intro automorphism
  apply Subgroup.map_le_iff_le_comap.mpr
  apply sSup_le
  rintro subgroup ⟨hnormal, hcoprime⟩
  apply Subgroup.map_le_iff_le_comap.mp
  exact normal_coprime_le_primeComplementCore prime (subgroup.map automorphism.toMonoidHom)
    (hnormal.map automorphism.toMonoidHom automorphism.surjective)
    (hcoprime.of_dvd_right (subgroup.card_map_dvd automorphism.toMonoidHom))

@[expose] def HasPrimeConstraint {G : Type*} [Group G] (prime : ℕ) : Prop :=
  ∃ normalGroup : Subgroup (G ⧸ primeComplementCore prime), normalGroup.Normal ∧
    IsPGroup prime normalGroup ∧ Subgroup.centralizer (normalGroup : Set _) ≤ normalGroup

theorem prime_constraint_signalizer_le_primeComplementCore
    {G : Type*} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (hodd : prime ≠ 2)
    (hconstraint : HasPrimeConstraint (G := G) prime)
    (actingGroup signalizer : Subgroup G) (hactor : IsPGroup prime actingGroup)
    (hsignalizer : prime.Coprime (Nat.card signalizer))
    (hinvariant : actingGroup ≤ Subgroup.normalizer (signalizer : Set G))
    (hcontains : ∀ element : G,
      element ∈ Subgroup.centralizer (actingGroup : Set G) →
      orderOf element = prime → element ∈ actingGroup) :
    signalizer ≤ primeComplementCore prime := by
  let : (primeComplementCore (G := G) prime).Normal := primeComplementCore_normal prime
  obtain ⟨normalGroup, hnormal, hpGroup, hcentralizer⟩ := hconstraint
  have hkernel : prime.Coprime
      (Nat.card (QuotientGroup.mk' (primeComplementCore (G := G) prime)).ker) := by
    rw [QuotientGroup.ker_mk']
    exact primeComplementCore_coprime prime
  have hbound := quotient_self_centralizing_core_signalizer_le_kernel prime hprime hodd
    (QuotientGroup.mk' (primeComplementCore (G := G) prime))
    (QuotientGroup.mk'_surjective _) hkernel normalGroup hnormal hpGroup hcentralizer
    actingGroup signalizer hactor hsignalizer hinvariant hcontains
  rwa [QuotientGroup.ker_mk'] at hbound

theorem ambient_prime_constraint_signalizer_le_core
    {G : Type*} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (hodd : prime ≠ 2)
    (overgroup actingGroup signalizer : Subgroup G)
    (hconstraint : HasPrimeConstraint (G := overgroup) prime)
    (hactor : IsPGroup prime actingGroup) (hactorLe : actingGroup ≤ overgroup)
    (hsignalizer : prime.Coprime (Nat.card signalizer)) (hsignalizerLe : signalizer ≤ overgroup)
    (hinvariant : actingGroup ≤ Subgroup.normalizer (signalizer : Set G))
    (hcontains : ∀ element : G, element ∈ overgroup →
      element ∈ Subgroup.centralizer (actingGroup : Set G) →
      orderOf element = prime → element ∈ actingGroup) :
    signalizer ≤ (primeComplementCore (G := overgroup) prime).map overgroup.subtype := by
  have hactorInternal : IsPGroup prime (actingGroup.subgroupOf overgroup) :=
    hactor.of_equiv (Subgroup.subgroupOfEquivOfLe hactorLe).symm
  have hcoprimeInternal : prime.Coprime (Nat.card (signalizer.subgroupOf overgroup)) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsignalizerLe).toEquiv]
    exact hsignalizer
  have hinvariantInternal : actingGroup.subgroupOf overgroup ≤
      Subgroup.normalizer (signalizer.subgroupOf overgroup : Set overgroup) := by
    rw [← Subgroup.subgroupOf_normalizer_eq hsignalizerLe]
    exact Subgroup.comap_mono hinvariant
  have hcontainsInternal : ∀ element : overgroup,
      element ∈ Subgroup.centralizer (actingGroup.subgroupOf overgroup : Set overgroup) →
      orderOf element = prime → element ∈ actingGroup.subgroupOf overgroup := by
    intro element hcentralizes horder
    apply hcontains element element.property
    · apply Subgroup.mem_centralizer_iff.mpr
      intro actingElement hactingElement
      exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hcentralizes
        (⟨actingElement, hactorLe hactingElement⟩ : overgroup) hactingElement)
    · rwa [Subgroup.orderOf_coe]
  have hbound := prime_constraint_signalizer_le_primeComplementCore prime hprime hodd hconstraint
    (actingGroup.subgroupOf overgroup) (signalizer.subgroupOf overgroup) hactorInternal
    hcoprimeInternal hinvariantInternal hcontainsInternal
  have hmapped := Subgroup.map_mono (f := overgroup.subtype) hbound
  rwa [Subgroup.map_subgroupOf_eq_of_le hsignalizerLe] at hmapped

theorem rank_two_maximal_pair_transitive_of_prime_constraint
    {G : Type*} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (hodd : prime ≠ 2)
    (actingGroup first second overgroup : Subgroup G)
    (hactor : IsPGroup prime actingGroup) (hactorLe : actingGroup ≤ overgroup)
    (hfirst : rankTwoMaximalInvariantTwoSubgroup actingGroup first)
    (hsecond : rankTwoMaximalInvariantTwoSubgroup actingGroup second)
    (hfirstLe : first ≤ overgroup) (hsecondLe : second ≤ overgroup)
    (hconstraint : HasPrimeConstraint (G := overgroup) prime)
    (hcontains : ∀ element : G, element ∈ overgroup →
      element ∈ Subgroup.centralizer (actingGroup : Set G) →
      orderOf element = prime → element ∈ actingGroup) :
    ∃ conjugator : G, conjugator ∈ Subgroup.centralizer (actingGroup : Set G) ∧
      first.map (MulAut.conj conjugator).toMonoidHom = second := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have htwoCoprime (twoGroup : Subgroup G) (htwo : IsPGroup 2 twoGroup) :
      prime.Coprime (Nat.card twoGroup) := by
    obtain ⟨exponent, hcard⟩ := IsPGroup.iff_card.mp htwo
    rw [hcard]
    exact ((Nat.coprime_primes hprime Nat.prime_two).mpr hodd).pow_right exponent
  let commonGroup := (primeComplementCore (G := overgroup) prime).map overgroup.subtype
  have hfirstCore : first ≤ commonGroup := ambient_prime_constraint_signalizer_le_core
    prime hprime hodd overgroup actingGroup first hconstraint hactor hactorLe
    (htwoCoprime first hfirst.1) hfirstLe hfirst.2.1 hcontains
  have hsecondCore : second ≤ commonGroup := ambient_prime_constraint_signalizer_le_core
    prime hprime hodd overgroup actingGroup second hconstraint hactor hactorLe
    (htwoCoprime second hsecond.1) hsecondLe hsecond.2.1 hcontains
  have hcommonCoprime : prime.Coprime (Nat.card commonGroup) :=
    (primeComplementCore_coprime prime).of_dvd_right
      ((primeComplementCore (G := overgroup) prime).card_map_dvd overgroup.subtype)
  have hcommonInvariant : actingGroup ≤ Subgroup.normalizer (commonGroup : Set G) := by
    have hnormal : (commonGroup.subgroupOf overgroup).Normal := by
      dsimp only [commonGroup]
      change (Subgroup.comap overgroup.subtype
        (Subgroup.map overgroup.subtype (primeComplementCore prime))).Normal
      rw [Subgroup.comap_map_eq_self_of_injective overgroup.subtype_injective]
      infer_instance
    exact hactorLe.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer
      (Subgroup.map_subtype_le _)).mp hnormal)
  exact rank_two_maximal_two_subgroups_common_signalizer_transitivity prime hprime actingGroup
    first second commonGroup hactor hfirst hsecond hcommonCoprime hcommonInvariant
    hfirstCore hsecondCore

theorem rank_two_nontransitive_pair_overgroup_not_prime_constrained
    {G : Type*} [Group G] [Finite G]
    (prime : ℕ) (hprime : prime.Prime) (hodd : prime ≠ 2)
    (actingGroup first second overgroup : Subgroup G)
    (hactor : IsPGroup prime actingGroup) (hactorLe : actingGroup ≤ overgroup)
    (hfirst : rankTwoMaximalInvariantTwoSubgroup actingGroup first)
    (hsecond : rankTwoMaximalInvariantTwoSubgroup actingGroup second)
    (hfirstLe : first ≤ overgroup) (hsecondLe : second ≤ overgroup)
    (hcontains : ∀ element : G, element ∈ overgroup →
      element ∈ Subgroup.centralizer (actingGroup : Set G) →
      orderOf element = prime → element ∈ actingGroup)
    (hnontransitive : ¬ ∃ conjugator : G,
      conjugator ∈ Subgroup.centralizer (actingGroup : Set G) ∧
      first.map (MulAut.conj conjugator).toMonoidHom = second) :
    ¬ HasPrimeConstraint (G := overgroup) prime := by
  intro hconstraint
  exact hnontransitive (rank_two_maximal_pair_transitive_of_prime_constraint prime hprime hodd
    actingGroup first second overgroup hactor hactorLe hfirst hsecond hfirstLe hsecondLe
    hconstraint hcontains)

end CFSG.RankThreeCoreUniqueness.Helpers

end

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open CFSG.RankThreeCoreUniqueness.Helpers
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem stepA_primeCore_eq_map (p : ℕ) (M : Subgroup G) :
    rankThreePrimeCore p M = (primeComplementCore (G := M) p).map M.subtype := by
  apply le_antisymm
  · refine sSup_le fun N hN => ?_
    obtain ⟨hNM, hnormal, hcop⟩ := hN
    rw [← map_subgroupOf_eq_of_le hNM]
    refine map_mono (normal_coprime_le_primeComplementCore p _ hnormal ?_)
    rwa [Nat.card_congr (subgroupOfEquivOfLe hNM).toEquiv]
  · refine le_sSup ⟨map_subtype_le _, ?_, ?_⟩
    · rw [show ((primeComplementCore (G := M) p).map M.subtype).subgroupOf M =
          primeComplementCore (G := M) p from
          comap_map_eq_self_of_injective M.subtype_injective _]
      infer_instance
    · rw [card_map_of_injective M.subtype_injective]
      exact primeComplementCore_coprime p

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L28Red
open CFSG.RankThreeCoreUniqueness.Helpers
open Subgroup
variable {X : Type} [Group X] [Finite X]

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3L28Red

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.RankThreeCoreUniqueness.Helpers
open Subgroup

public theorem u3q_mk_inj {C : Type*} [Group C] [Finite C] {T : Subgroup C} (hT : IsPGroup 3 T)
    {a b : C} (ha : a ∈ T) (hb : b ∈ T)
    (h : QuotientGroup.mk' (primeComplementCore (G := C) 3) a =
      QuotientGroup.mk' (primeComplementCore (G := C) 3) b) : a = b := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hO : a⁻¹ * b ∈ primeComplementCore (G := C) 3 := QuotientGroup.eq.mp h
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hT ⟨a⁻¹ * b, T.mul_mem (T.inv_mem ha) hb⟩
  rw [Subgroup.orderOf_mk] at hk
  have h1 : orderOf (a⁻¹ * b) = 1 := Nat.eq_one_of_dvd_coprimes
    (Nat.Coprime.pow_left k (primeComplementCore_coprime 3)) (dvd_of_eq hk)
    (Subgroup.orderOf_dvd_natCard _ hO)
  rwa [orderOf_eq_one_iff, inv_mul_eq_one] at h1

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.RankThreeCoreUniqueness.Helpers
open Subgroup
variable {Y : Type*} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem eq_bot_of_normalized_coprime (hcore : primeComplementCore (G := Y) 3 = ⊥)
    {O : Subgroup Y} (hcop : Nat.Coprime 3 (Nat.card O)) (hn : ∀ g : Y, ∀ o ∈ O, g * o * g⁻¹ ∈ O) :
    O = ⊥ := by
  have hnormal : O.Normal := ⟨fun o ho g => hn g o ho⟩
  have := normal_coprime_le_primeComplementCore 3 O hnormal hcop
  rwa [hcore, le_bot_iff] at this

end CFSG.LocalAnalysis.RankFourTheoremC

namespace CFSG.LocalAnalysis.RankFourTheoremC
open CFSG.RankThreeCoreUniqueness.Helpers
open Subgroup
variable {Y : Type*} [Group Y] [Finite Y]

public theorem eq_bot_of_normal_in_normal (hcore : primeComplementCore (G := Y) 3 = ⊥)
    {C D : Subgroup Y} [C.Normal] (hDC : D ≤ C) (hcop : Nat.Coprime 3 (Nat.card D))
    (hn : ∀ c ∈ C, ∀ d ∈ D, c * d * c⁻¹ ∈ D) : D = ⊥ := by
  set A : Subgroup C := primeComplementCore (G := C) 3 with hA
  have : A.Characteristic := primeComplementCore_characteristic 3
  have hD' : (D.subgroupOf C).Normal :=
    ⟨fun d hd c => Subgroup.mem_subgroupOf.mpr (hn c c.2 d (Subgroup.mem_subgroupOf.mp hd))⟩
  have hDA : D.subgroupOf C ≤ A := by
    refine normal_coprime_le_primeComplementCore 3 _ hD' ?_
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDC).toEquiv]
    exact hcop
  have hAn : (A.map C.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  have hAcop : Nat.Coprime 3 (Nat.card (A.map C.subtype)) := by
    rw [Subgroup.card_map_of_injective C.subtype_injective]
    exact primeComplementCore_coprime 3
  have hAbot : A.map C.subtype = ⊥ := by
    have := normal_coprime_le_primeComplementCore 3 _ hAn hAcop
    rwa [hcore, le_bot_iff] at this
  rw [eq_bot_iff]
  intro d hd
  have h1 : (⟨d, hDC hd⟩ : C) ∈ A := hDA (Subgroup.mem_subgroupOf.mpr hd)
  have h2 : d ∈ A.map C.subtype := ⟨⟨d, hDC hd⟩, h1, rfl⟩
  rw [hAbot] at h2
  exact h2

end CFSG.LocalAnalysis.RankFourTheoremC

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem relPPrimeCore_eq_map_self {p : ℕ} (_hp : p.Prime) (C : Subgroup G) :
    CFSG.Open.relPPrimeCore p C =
      (CFSG.RankThreeCoreUniqueness.Helpers.primeComplementCore (G := ↥C) p).map C.subtype := by
  have : Fact p.Prime := ⟨_hp⟩
  apply le_antisymm
  · refine sSup_le fun N hN => ?_
    obtain ⟨hNC, hNn, hNc⟩ := hN
    have h1 : N.subgroupOf C ≤
        CFSG.RankThreeCoreUniqueness.Helpers.primeComplementCore (G := ↥C) p := by
      refine le_sSup ⟨hNn, ?_⟩
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNC).toEquiv]
      exact hNc
    calc N = (N.subgroupOf C).map C.subtype := (Subgroup.map_subgroupOf_eq_of_le hNC).symm
      _ ≤ _ := Subgroup.map_mono h1
  · refine le_sSup ⟨?_, ?_, ?_⟩
    · rintro _ ⟨y, -, rfl⟩
      exact y.2
    · show (Subgroup.comap C.subtype
        ((CFSG.RankThreeCoreUniqueness.Helpers.primeComplementCore (G := ↥C) p).map
          C.subtype)).Normal
      rw [Subgroup.comap_map_eq_self_of_injective C.subtype_injective]
      infer_instance
    · rw [Subgroup.card_map_of_injective C.subtype_injective]
      exact CFSG.RankThreeCoreUniqueness.Helpers.primeComplementCore_coprime p

end CFSG.LocalAnalysis.RankThreeUC.AGL81C
