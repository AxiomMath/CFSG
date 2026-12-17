module

public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.RankThreeEvenClassification.ThetaCore
public import CFSG.LocalAnalysis.RankThreeEvenClassification.ThetaIntersection

public section

namespace CFSG.RankThree.LocalRank

open CFSG

@[expose] noncomputable def aschbacherSolvableCore (p : ℕ) (H : Type*) [Group H] : Subgroup H :=
  inSubgroup (pPrimeCore p) (solvableRadical H)

theorem aschbacherSolvableCore_eq_aschbacherTheta {p : ℕ} (hp : p.Prime) (H : Type*) [Group H] :
    aschbacherSolvableCore p H = CFSG.RankThreeEvenClassification.Helpers.aschbacherTheta H p := by
  have hcore : pPrimeCore p (solvableRadical H) =
      CFSG.RankThreeEvenClassification.Helpers.primeComplementCore (solvableRadical H) p :=
    congrArg sSup (Set.ext fun N => and_congr_right fun _ => hp.coprime_iff_not_dvd)
  simp only [aschbacherSolvableCore, inSubgroup, hcore]
  rfl

theorem solvable_prime_complement_core_characterization {H : Type*} [Group H] [Finite H]
    {p : ℕ} (hp : p.Prime) :
    Group.IsSolvable (aschbacherSolvableCore p H) ∧
    (aschbacherSolvableCore p H).Characteristic ∧
    ¬p ∣ Nat.card (aschbacherSolvableCore p H) ∧
    (∀ N : Subgroup H, N.Normal → Group.IsSolvable N → ¬p ∣ Nat.card N →
      N ≤ aschbacherSolvableCore p H) ∧
    IsGreatest {N : Subgroup H | N.Normal ∧ Group.IsSolvable N ∧ ¬p ∣ Nat.card N}
      (aschbacherSolvableCore p H) ∧
    (∀ M : Subgroup H,
      IsGreatest {N : Subgroup H | N.Normal ∧ Group.IsSolvable N ∧ ¬p ∣ Nat.card N} M →
        M = aschbacherSolvableCore p H) ∧
    ∀ r : ℕ, r.Prime → r ≠ p → pCore r H ≤ aschbacherSolvableCore p H := by
  have hθ := aschbacherSolvableCore_eq_aschbacherTheta hp H
  obtain ⟨hnormal, hsolvable, hcomplement⟩ :=
    CFSG.RankThreeEvenClassification.Helpers.aschbacherTheta_properties H p hp
  have hmax : ∀ N : Subgroup H, N.Normal → Group.IsSolvable N → ¬p ∣ Nat.card N →
      N ≤ aschbacherSolvableCore p H := by
    intro N hN hNs hNp
    rw [hθ, CFSG.RankThreeEvenClassification.Helpers.aschbacherTheta_eq_solvablePrimeComplementCore
      H p hp]
    exact CFSG.RankThreeEvenClassification.Helpers.le_solvablePrimeComplementCore p N hN hNs hNp
  have hgreatest : IsGreatest {N : Subgroup H | N.Normal ∧ Group.IsSolvable N ∧ ¬p ∣ Nat.card N}
      (aschbacherSolvableCore p H) :=
    ⟨hθ ▸ ⟨hnormal, hsolvable, hcomplement⟩, fun N ⟨hN, hNs, hNp⟩ => hmax N hN hNs hNp⟩
  have hchar := CFSG.RankThreeEvenClassification.Helpers.aschbacherTheta_characteristic H p hp
  refine ⟨hθ ▸ hsolvable, hθ ▸ hchar, hθ ▸ hcomplement, hmax, hgreatest,
    fun M hM => hM.unique hgreatest, ?_⟩
  intro r hr hrp
  have : Fact r.Prime := ⟨hr⟩
  have hpg : IsPGroup r (pCore r H) := pCore_isPGroup
  have : Group.IsNilpotent (pCore r H) := hpg.isNilpotent
  apply hmax _ pCore_normal inferInstance
  intro hdvd
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpg
  rw [hk] at hdvd
  exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hdvd)).symm

instance aschbacherSolvableCore_normal (p : ℕ) (H : Type*) [Group H] :
    (aschbacherSolvableCore p H).Normal := by
  have : (solvableRadical H).Normal := Subgroup.sSup_normal _ fun _ hN => hN.1
  exact ConjAct.normal_of_characteristic_of_normal

theorem aschbacherSolvableCore_eq_solvablePrimeComplementCore {p : ℕ} (hp : p.Prime)
    (H : Type*) [Group H] [Finite H] :
    aschbacherSolvableCore p H =
      CFSG.RankThreeEvenClassification.Helpers.solvablePrimeComplementCore H p := by
  rw [aschbacherSolvableCore_eq_aschbacherTheta hp,
    CFSG.RankThreeEvenClassification.Helpers.aschbacherTheta_eq_solvablePrimeComplementCore H p hp]

theorem inSubgroup_aschbacherSolvableCore_eq_thetaCoreOf {p : ℕ} (hp : p.Prime) {X : Type*}
    [Group X] [Finite X] (K : Subgroup X) :
    inSubgroup (aschbacherSolvableCore p) K =
      CFSG.RankThreeEvenClassification.Helpers.thetaCoreOf p K := by
  simp only [inSubgroup, CFSG.RankThreeEvenClassification.Helpers.thetaCoreOf,
    aschbacherSolvableCore_eq_solvablePrimeComplementCore hp]

end CFSG.RankThree.LocalRank

end

namespace CFSG.RankThree.PartTwo.Sec17.Proof171Steps
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.PartTwo.Sec13.RonanStep131b.s1gen_theta_le (X : Subgroup G) : inSubgroup (aschbacherSolvableCore 3) X ≤ X :=
  Subgroup.map_subtype_le _

end CFSG.RankThree.PartTwo.Sec17.Proof171Steps

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148B.PS
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank

public theorem theta_characteristic (H : Type*) [Group H] [Finite H] :
    (aschbacherSolvableCore 3 H).Characteristic :=
  (solvable_prime_complement_core_characterization (H := H) Nat.prime_three).2.1

end CFSG.RankThree.PartTwo.Sec14.Ronan148B.PS

namespace CFSG.RankThree.PartOne.Vanish
open CFSG
open CFSG.RankThree.LocalRank
variable {G : Type*} [Group G]

public theorem not_dvd_card_inSubgroup_aschbacherSolvableCore [Finite G] {p : ℕ} (hp : p.Prime)
    (H : Subgroup G) : ¬ p ∣ Nat.card (inSubgroup (aschbacherSolvableCore p) H) := by
  rw [inSubgroup_aschbacherSolvableCore_eq_thetaCoreOf hp]
  exact RankThreeEvenClassification.Helpers.thetaCoreOf_prime_complement p hp H

end CFSG.RankThree.PartOne.Vanish

namespace CFSG.RankThree.PartTwo.Sec6
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open scoped commutatorElement Pointwise
variable {X : Type*} [Group X] [Finite X]

public theorem _root_.CFSG.RankThree.PartTwo.Sec11.compT_fitting_le_pCore_three (hθ : aschbacherSolvableCore 3 X = ⊥) :
    fittingSubgroup X ≤ CFSG.pCore 3 X := by
  rw [fitting_eq_sup_pCore]
  refine iSup_le fun p => ?_
  have hp : (p.1 : ℕ).Prime := Nat.prime_of_mem_primeFactors p.1.2
  by_cases h3 : (p.1 : ℕ) = 3
  · rw [h3]
  · have := (solvable_prime_complement_core_characterization (H := X) Nat.prime_three).2.2.2.2.2.2
      p.1 hp h3
    rw [hθ] at this
    exact this.trans bot_le

end CFSG.RankThree.PartTwo.Sec6

namespace CFSG.RankThree.PartTwo.Sec10
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

public theorem _root_.CFSG.RankThree.PartTwo.KFacts.not_three_dvd_card_aschbacherSolvableCore (L : Subgroup G) :
    ¬ 3 ∣ Nat.card (aschbacherSolvableCore 3 L) :=
  (solvable_prime_complement_core_characterization (H := L) Nat.prime_three).2.2.1

end CFSG.RankThree.PartTwo.Sec10

namespace CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Proving
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank

public theorem aschbacherSolvableCore_eq_bot_of_simple {X : Type} [Group X] [IsSimpleGroup X]
    (hns : ¬ Group.IsSolvable X) : aschbacherSolvableCore 3 X = ⊥ := by
  have hR : CFSG.solvableRadical X = ⊥ := by
    refine le_bot_iff.mp (sSup_le ?_)
    rintro N ⟨hN, hsol⟩
    have := hN
    rcases Subgroup.Normal.eq_bot_or_eq_top N with h | h
    · exact le_of_eq h
    · exfalso
      apply hns
      rw [h] at hsol
      exact Group.isSolvable_of_surjective (f := (⊤ : Subgroup X).subtype)
        (fun x => ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩)
  unfold aschbacherSolvableCore inSubgroup
  rw [hR]
  rw [eq_bot_iff]
  rintro _ ⟨y, -, rfl⟩
  have : y = 1 := Subsingleton.elim _ _
  simp [this]

end CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Proving

namespace CFSG.RankThree.PartOne.Q1327
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open scoped commutatorElement

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.KL3FactsProof.le_theta_of_normal' {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {J V₀ : Subgroup G} (hVJ : V₀ ≤ J) (hVn : ∀ x ∈ J, ∀ v ∈ V₀, x * v * x⁻¹ ∈ V₀)
    (hVs : Group.IsSolvable ↥V₀) (hVp : ¬ p ∣ Nat.card ↥V₀) : V₀ ≤ inSubgroup (aschbacherSolvableCore p) J := by
  have hn : (V₀.subgroupOf J).Normal := ⟨fun x hx g => by
    have hxV : (x : G) ∈ V₀ := Subgroup.mem_subgroupOf.mp hx
    exact Subgroup.mem_subgroupOf.mpr (hVn g g.2 x hxV)⟩
  have hsol : Group.IsSolvable ↥(V₀.subgroupOf J) :=
    Group.isSolvable_of_isSolvable_injective (f := (Subgroup.subgroupOfEquivOfLe hVJ).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hVJ).injective
  have hcard : Nat.card ↥(V₀.subgroupOf J) = Nat.card ↥V₀ :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVJ).toEquiv
  have hle := (solvable_prime_complement_core_characterization (H := ↥J) hp).2.2.2.1 _ hn hsol
    (by rw [hcard]; exact hVp)
  intro v hv
  exact ⟨⟨v, hVJ hv⟩, hle (Subgroup.mem_subgroupOf.mpr hv), rfl⟩

end CFSG.RankThree.PartOne.Q1327

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148V
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec11.not_three_dvd_card_inSubgroup_theta (X : Subgroup G) :
    ¬ 3 ∣ Nat.card (inSubgroup (aschbacherSolvableCore 3) X : Subgroup G) := by
  have h := (solvable_prime_complement_core_characterization (H := ↥X) Nat.prime_three).2.2.1
  change ¬ 3 ∣ Nat.card ((aschbacherSolvableCore 3 ↥X).map X.subtype)
  rwa [Subgroup.card_map_of_injective X.subtype_injective]

end CFSG.RankThree.PartTwo.Sec14.Ronan148V

namespace CFSG.RankThree.PartTwo.Sec16.Res11Out
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec16.Proof1617.not_three_dvd_card_thetaG (L : Subgroup G) :
    ¬ 3 ∣ Nat.card ((aschbacherSolvableCore 3 ↥L).map L.subtype) := by
  obtain ⟨-, -, hc3, -⟩ :=
    solvable_prime_complement_core_characterization (H := ↥L) Nat.prime_three
  rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _)]
  exact hc3

end CFSG.RankThree.PartTwo.Sec16.Res11Out

namespace CFSG.RankThree.PartTwo.Sec16.Steps165
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
variable {G : Type} [Group G] [Finite G]

public theorem not_dvd_card_of_quot {L : Subgroup G}
    (h : ¬ 27 ∣ Nat.card (↥L ⧸ aschbacherSolvableCore 3 ↥L)) : ¬ 27 ∣ Nat.card L := by
  intro h27
  have hθ : ¬ 3 ∣ Nat.card (aschbacherSolvableCore 3 ↥L) :=
    (solvable_prime_complement_core_characterization (H := ↥L) Nat.prime_three).2.2.1
  have hcop : Nat.Coprime (3 ^ 3) (Nat.card (aschbacherSolvableCore 3 ↥L)) :=
    Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hθ)
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (aschbacherSolvableCore 3 ↥L)] at h27
  exact h (hcop.dvd_of_dvd_mul_right h27)

end CFSG.RankThree.PartTwo.Sec16.Steps165

namespace CFSG.RankThree.PartTwo.Sec6.BThreeCensus
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open scoped commutatorElement
variable {Y₀ : Type*} [Group Y₀] [Finite Y₀]

public theorem center_quotient_theta_eq_bot (h3 : ¬ 3 ∣ Nat.card Y₀) :
    Subgroup.center (Y₀ ⧸ aschbacherSolvableCore 3 Y₀) = ⊥ := by
  set θ := aschbacherSolvableCore 3 Y₀ with hθ
  obtain ⟨hθs, -, -, hmax, -⟩ := solvable_prime_complement_core_characterization (H := Y₀)
    Nat.prime_three
  set D := (Subgroup.center (Y₀ ⧸ θ)).comap (QuotientGroup.mk' θ) with hD
  have hDn : D.Normal := (Subgroup.center (Y₀ ⧸ θ)).normal_comap _
  have hθD : θ ≤ D := fun x hx => by
    change (QuotientGroup.mk' θ x) ∈ Subgroup.center (Y₀ ⧸ θ)
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _
  have hDs : Group.IsSolvable D := by
    let g : D →* Subgroup.center (Y₀ ⧸ θ) :=
      ((QuotientGroup.mk' θ).comp D.subtype).codRestrict _ fun d => d.2
    have : Group.IsSolvable θ := hθs
    refine Group.isSolvable_of_ker_le_range (Subgroup.inclusion hθD) g fun d hd => ?_
    have hd' : (QuotientGroup.mk' θ (d : Y₀)) = 1 := congrArg Subtype.val hd
    exact ⟨⟨d, (QuotientGroup.eq_one_iff _).mp hd'⟩, rfl⟩
  have hD3 : ¬ 3 ∣ Nat.card D := fun h => h3 (h.trans (Subgroup.card_subgroup_dvd_card D))
  have hDθ : D ≤ θ := hmax D hDn hDs hD3
  rw [eq_bot_iff]
  intro z hz
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
  have hyD : y ∈ D := hz
  rw [Subgroup.mem_bot]
  exact (QuotientGroup.eq_one_iff y).mpr (hDθ hyD)

end CFSG.RankThree.PartTwo.Sec6.BThreeCensus

namespace CFSG.RankThree.PartOne.KCSpComm

public theorem conj_mem_inSubgroup_core {G : Type*} [Group G] (q : ℕ) (C : Subgroup G) {g s : G}
    (hg : g ∈ C) (hs : s ∈ CFSG.inSubgroup (CFSG.RankThree.LocalRank.aschbacherSolvableCore q) C) :
    g * s * g⁻¹ ∈ CFSG.inSubgroup (CFSG.RankThree.LocalRank.aschbacherSolvableCore q) C := by
  obtain ⟨s', hs', rfl⟩ := hs
  refine ⟨⟨g, hg⟩ * s' * ⟨g, hg⟩⁻¹, ?_, by simp⟩
  exact (inferInstance : (CFSG.RankThree.LocalRank.aschbacherSolvableCore q C).Normal).conj_mem
    s' hs' ⟨g, hg⟩

end CFSG.RankThree.PartOne.KCSpComm

namespace CFSG.RankThree.PartOne.KCSpComm

public theorem inSubgroup_core_le {G : Type*} [Group G] (q : ℕ) (C : Subgroup G) :
    CFSG.inSubgroup (CFSG.RankThree.LocalRank.aschbacherSolvableCore q) C ≤ C :=
  Subgroup.map_subtype_le _

end CFSG.RankThree.PartOne.KCSpComm

namespace CFSG.RankThree.PartTwo.Sec15.Proof1510Steps
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec11.isSolvable_inSubgroup_theta (L : Subgroup G) :
    Group.IsSolvable (inSubgroup (aschbacherSolvableCore 3) L) := by
  have hs := (solvable_prime_complement_core_characterization (H := ↥L) Nat.prime_three).1
  exact Group.isSolvable_of_surjective
    (f := (L.subtype.subgroupMap (aschbacherSolvableCore 3 ↥L)))
    (MonoidHom.subgroupMap_surjective _ _)

end CFSG.RankThree.PartTwo.Sec15.Proof1510Steps

namespace CFSG.RankThree.PartTwo.Sec4.Item422Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
variable {Q : Type*} [Group Q] [Finite Q]

public theorem inSubgroup_theta_solvable_coprime (N : Subgroup Q) :
    Group.IsSolvable (inSubgroup (aschbacherSolvableCore 3) N) ∧
      ¬ 3 ∣ Nat.card (inSubgroup (aschbacherSolvableCore 3) N) := by
  obtain ⟨hsol, -, h3, -⟩ := solvable_prime_complement_core_characterization (H := N)
    Nat.prime_three
  let e := (aschbacherSolvableCore 3 N).equivMapOfInjective N.subtype N.subtype_injective
  refine ⟨Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective, fun h => h3 ?_⟩
  rw [Nat.card_congr e.toEquiv]
  exact h

end CFSG.RankThree.PartTwo.Sec4.Item422Proof

namespace CFSG.RankThree.PartTwo.Sec8.Hering88LC
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open scoped MatrixGroups commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec11.eq_one_of_mem_theta_of_pow_eq_one {K : Subgroup G} {x : K}
    (hx : x ∈ aschbacherSolvableCore 3 K) {e : ℕ} (hxe : x ^ 3 ^ e = 1) : x = 1 := by
  obtain ⟨-, -, hθ3, -, -⟩ :=
    solvable_prime_complement_core_characterization (H := K) Nat.prime_three
  have h1 : orderOf x ∣ 3 ^ e := orderOf_dvd_of_pow_eq_one hxe
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp h1
  have h2 : orderOf x ∣ Nat.card (aschbacherSolvableCore 3 K) := by
    have e' : orderOf x = orderOf (⟨x, hx⟩ : aschbacherSolvableCore 3 K) :=
      Subgroup.orderOf_coe (⟨x, hx⟩ : aschbacherSolvableCore 3 K)
    rw [e']
    exact orderOf_dvd_natCard _
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [pow_zero] at hj
    exact orderOf_eq_one_iff.mp hj
  · exfalso
    apply hθ3
    rw [hj] at h2
    exact (dvd_pow_self 3 hj0.ne').trans h2

end CFSG.RankThree.PartTwo.Sec8.Hering88LC

namespace CFSG.RankThree.PartTwo.Sec11
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem eq_one_of_mem_inSubgroup_theta {L : Subgroup G} {z : G}
    (hz : z ∈ inSubgroup (aschbacherSolvableCore 3) L) (hz3 : z ^ 3 = 1) : z = 1 := by
  have h1 : orderOf z ∣ 3 := orderOf_dvd_of_pow_eq_one hz3
  have h2 := Subgroup.orderOf_dvd_natCard _ hz
  have hcop : Nat.Coprime 3 (Nat.card (inSubgroup (aschbacherSolvableCore 3) L)) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (not_three_dvd_card_inSubgroup_theta L)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)

end CFSG.RankThree.PartTwo.Sec11

namespace CFSG.RankThree.PartTwo.Sec21.Item224Res5Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank

public theorem aschbacherSolvableCore_le_center {Q : Type*} [Group Q] [Finite Q]
    (hQ : CFSG.IsQuasisimple Q) : aschbacherSolvableCore 3 Q ≤ Subgroup.center Q := by
  obtain ⟨hθs, -, -, -, -⟩ :=
    solvable_prime_complement_core_characterization (H := Q) Nat.prime_three
  rcases HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_normal_dichotomy hQ
      (aschbacherSolvableCore 3 Q) with h | h
  · exact h
  · exfalso
    have hsol' : Group.IsSolvable Q := by
      have hsol : Group.IsSolvable ↥(aschbacherSolvableCore 3 Q) := hθs
      rw [h] at hsol
      exact Group.isSolvable_of_surjective
        (f := (Subgroup.topEquiv : ↥(⊤ : Subgroup Q) ≃* Q).toMonoidHom) (MulEquiv.surjective _)
    obtain ⟨hperf, -, a, b, hab⟩ := hQ
    have : Nontrivial (Q ⧸ Subgroup.center Q) := ⟨⟨a * b, b * a, hab⟩⟩
    have : Nontrivial Q := (QuotientGroup.mk_surjective (s := Subgroup.center Q)).nontrivial
    exact (Group.IsPerfect.not_isSolvable Q) hsol'

end CFSG.RankThree.PartTwo.Sec21.Item224Res5Proof

namespace CFSG.RankThree.PartTwo.Sec4.Item424Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
variable {H : Type*} [Group H] [Finite H]

public theorem card_comap_mk (K : Subgroup (H ⧸ aschbacherSolvableCore 3 H)) :
    Nat.card (K.comap (QuotientGroup.mk' (aschbacherSolvableCore 3 H))) =
      Nat.card K * Nat.card (aschbacherSolvableCore 3 H) := by
  set θ := aschbacherSolvableCore 3 H
  have h1 := Subgroup.card_mul_index (K.comap (QuotientGroup.mk' θ))
  have h2 : (K.comap (QuotientGroup.mk' θ)).index = K.index :=
    Subgroup.index_comap_of_surjective K (QuotientGroup.mk'_surjective θ)
  have h3 := Subgroup.card_mul_index K
  have h4 := Subgroup.card_eq_card_quotient_mul_card_subgroup θ
  have hpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  rw [h2] at h1
  have h5 : Nat.card (K.comap (QuotientGroup.mk' θ)) * K.index =
      (Nat.card K * Nat.card θ) * K.index := by
    rw [h1, h4, ← h3]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos h5

end CFSG.RankThree.PartTwo.Sec4.Item424Proof

namespace CFSG.RankThree.PartTwo.Sec13.Ronan138P5
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem eq_one_of_mem_inSubgroup_theta {L : Subgroup G} {x : G}
    (hx : x ∈ inSubgroup (aschbacherSolvableCore 3) L) {k : ℕ} (hk : x ^ (3 ^ k) = 1) :
    x = 1 := by
  obtain ⟨t, ht, rfl⟩ := hx
  have h1 : orderOf (⟨t, ht⟩ : aschbacherSolvableCore 3 L) ∣ 3 ^ k := by
    apply orderOf_dvd_of_pow_eq_one
    apply Subtype.ext
    apply Subtype.ext
    simpa using hk
  have h2 := orderOf_dvd_natCard (⟨t, ht⟩ : aschbacherSolvableCore 3 L)
  have hcop : Nat.Coprime (3 ^ k) (Nat.card (aschbacherSolvableCore 3 L)) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      (KFacts.not_three_dvd_card_aschbacherSolvableCore L))
  have h3 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)
  have : t = 1 := congrArg Subtype.val h3
  simp [this]

end CFSG.RankThree.PartTwo.Sec13.Ronan138P5

namespace CFSG.RankThree.PartTwo.Sec6.Res611E81
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
variable {G : Type} [Group G] [Finite G]

public theorem inf_theta_eq_bot {L B : Subgroup G} (hB : IsPGroup 3 B) :
    B ⊓ inSubgroup (aschbacherSolvableCore 3) L = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hk⟩ := hB.exists_card_eq
  exact (Subgroup.disjoint_of_coprime_natCard (by
    rw [hk]
    exact Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
      (Item422Proof.inSubgroup_theta_solvable_coprime L).2))).eq_bot

end CFSG.RankThree.PartTwo.Sec6.Res611E81

namespace CFSG.RankThree.PartTwo.Sec10.Sec10XProof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
variable {Q : Type} [Group Q] [Finite Q]

public theorem isPGroup_center_of_theta_eq_bot (hθ : aschbacherSolvableCore 3 Q = ⊥) :
    IsPGroup 3 (Subgroup.center Q) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨-, -, -, hmax, -⟩ :=
    solvable_prime_complement_core_characterization (H := Q) Nat.prime_three
  rw [IsPGroup.iff_card]
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {r} hr hrdvd => ?_⟩
  by_contra hr3
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' r hrdvd
  have hzc : Subgroup.zpowers (z : Q) ≤ Subgroup.center Q :=
    Subgroup.zpowers_le.mpr z.2
  have hN : (Subgroup.zpowers (z : Q)).Normal := Subgroup.normal_of_le_center hzc
  have hS : Group.IsSolvable (Subgroup.zpowers (z : Q)) :=
    Group.isSolvable_of_comm fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hzc y.2) x)
  have hz3 : ¬ 3 ∣ Nat.card (Subgroup.zpowers (z : Q)) := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz]
    intro h3
    exact hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h3).symm
  have hle := hmax _ hN hS hz3
  rw [hθ, le_bot_iff, Subgroup.zpowers_eq_bot] at hle
  have h1 : z = 1 := Subtype.ext hle
  rw [h1, orderOf_one] at hz
  exact hr.one_lt.ne hz

end CFSG.RankThree.PartTwo.Sec10.Sec10XProof

namespace CFSG.RankThree.PartTwo.Sec4.Res417Four
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank

public theorem theta_le_center {Y : Type*} [Group Y] [Finite Y] {p : ℕ} (hp : p.Prime)
    (hY : IsQuasisimple Y) : aschbacherSolvableCore p Y ≤ Subgroup.center Y := by
  rcases CFSG.LocalCores.quasisimple_normal_subgroups hY
    (inferInstance : (aschbacherSolvableCore p Y).Normal) with h | h
  · exfalso
    have hsol : Group.IsSolvable (aschbacherSolvableCore p Y) :=
      (solvable_prime_complement_core_characterization (H := Y) hp).1
    rw [h] at hsol
    have hsolY : Group.IsSolvable Y := Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.topEquiv (G := Y)).symm.toMonoidHom)
      (Subgroup.topEquiv (G := Y)).symm.injective
    have := hY.1
    have := CFSG.LocalCores.isQuasisimple_nontrivial hY
    exact Group.IsPerfect.not_isSolvable _ hsolY
  · exact h

end CFSG.RankThree.PartTwo.Sec4.Res417Four
