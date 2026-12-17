module

public import CFSG.Foundations.Basic
import CFSG.FeitThompson.OddOrderTheorem
import Mathlib.Algebra.Torsor.Defs

namespace CFSG.ComponentClassification.Asc75T4

public theorem even_card_of_isComponent {A : Type*} [Group A] [Finite A] {C : Subgroup A}
    (hC : CFSG.IsComponent C) : Even (Nat.card C) := by
  by_contra hodd
  have hs : Group.IsSolvable C := CFSG.FeitThompson.isSolvable_of_odd_natCard _ (Nat.not_even_iff_odd.mp hodd)
  have : Nontrivial C := CFSG.LocalCores.isQuasisimple_nontrivial hC.1
  have : Group.IsPerfect C := hC.1.1
  exact Group.IsPerfect.not_isSolvable C hs

end CFSG.ComponentClassification.Asc75T4

namespace CFSG.ComponentClassification.FooteLit
open CFSG
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem not_odd_card_of_isQuasisimple {Q : Type*} [Group Q] [Finite Q] (hQ : IsQuasisimple Q) :
    ¬ Odd (Nat.card Q) := by
  intro hodd
  obtain ⟨-, hs, a, b, hab⟩ := hQ
  have hsol : Group.IsSolvable Q := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
  have hsol' : Group.IsSolvable (Q ⧸ center Q) := inferInstance
  exact hab ((IsSimpleGroup.comm_iff_isSolvable.mpr hsol') a b)

end CFSG.ComponentClassification.FooteLit

namespace CFSG.Quasithin.Gold14610

public theorem normal_le_center_of_odd {B : Type*} [Group B] [Finite B] (hB : CFSG.IsQuasisimple B)
    {S : Subgroup B} (hS : S.Normal) (hodd : Odd (Nat.card S)) : S ≤ Subgroup.center B := by
  rcases CFSG.LocalCores.quasisimple_normal_subgroups hB hS with h | h
  · exfalso
    subst h
    have hBodd : Odd (Nat.card B) := by simpa [Subgroup.card_top] using hodd
    have := CFSG.FeitThompson.isSolvable_of_odd_natCard B hBodd
    have := CFSG.LocalCores.isQuasisimple_nontrivial hB
    have := hB.1
    exact Group.IsPerfect.not_isSolvable B ‹_›
  · exact h

end CFSG.Quasithin.Gold14610

namespace CFSG.SectionRank.QTK.CentreFact

public theorem two_dvd_card_of_quasisimple_layer {Q : Type*} [Group Q] [Finite Q]
    (hQ : CFSG.IsQuasisimple Q) : 2 ∣ Nat.card Q := by
  by_contra h
  have hs : Group.IsSolvable Q :=
    CFSG.FeitThompson.isSolvable_of_odd_natCard _ (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h))
  have hn : Nontrivial Q := CFSG.LocalCores.isQuasisimple_nontrivial hQ
  have hp : Group.IsPerfect Q := hQ.1
  exact Group.IsPerfect.not_isSolvable Q hs

end CFSG.SectionRank.QTK.CentreFact

namespace CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.Gomi1P
open Subgroup
open CFSG
open scoped commutatorElement Pointwise
variable {X : Type} [Group X] [Finite X]

public theorem even_card_of_isComponent {K : Subgroup X} (hK : IsComponent K) : Even (Nat.card K) := by
  by_contra hodd
  have hsol : Group.IsSolvable K := CFSG.FeitThompson.isSolvable_of_odd_natCard _ (Nat.not_even_iff_odd.mp hodd)
  have : Nontrivial K := LocalCores.isQuasisimple_nontrivial hK.1
  have : Group.IsPerfect K := hK.1.1
  exact Group.IsPerfect.not_isSolvable K hsol

end CFSG.LocalAnalysis.EvenBN.UnitaryFiveTwo.Gomi1P

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

public theorem exists_involution_of_not_solvable {K : Type*} [Group K] [Finite K]
    (hK : ¬ Group.IsSolvable K) : ∃ u : K, orderOf u = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine exists_prime_orderOf_dvd_card' 2 ?_
  by_contra h
  exact hK (CFSG.FeitThompson.isSolvable_of_odd_natCard _ (Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 h)))

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.ProperTwoGeneratedCore.Lemma37
variable {X : Type} [Group X] [Finite X]

public theorem two_dvd_card_of_isComponent {L : Subgroup X} (hL : CFSG.IsComponent L) :
    2 ∣ Nat.card L := by
  by_contra hodd
  have hsolv : Group.IsSolvable L :=
    CFSG.FeitThompson.isSolvable_of_odd_natCard _ (Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hodd))
  have : Group.IsPerfect L := hL.1.1
  have : IsSimpleGroup (L ⧸ Subgroup.center L) := hL.1.2.1
  have : Nontrivial L := (QuotientGroup.mk'_surjective (Subgroup.center L)).nontrivial
  exact Group.IsPerfect.not_isSolvable L hsolv

end CFSG.ProperTwoGeneratedCore.Lemma37

namespace CFSG.GH74.Generic.S1
open Subgroup
variable {G : Type} [Group G]

public theorem isSolvable_normalizer_sylow [Finite G] (S : Sylow 2 G) :
    Group.IsSolvable (normalizer ((S : Subgroup G) : Set G)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set M : Subgroup G := normalizer ((S : Subgroup G) : Set G) with hM
  have hle : (S : Subgroup G) ≤ M := Subgroup.le_normalizer
  have hnorm : ((S : Subgroup G).subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hle).2 le_rfl
  have hp : IsPGroup 2 ↥((S : Subgroup G).subgroupOf M) :=
    S.isPGroup.of_equiv (Subgroup.subgroupOfEquivOfLe hle).symm
  have hSsolv : Group.IsSolvable ↥((S : Subgroup G).subgroupOf M) := by
    have hnil := hp.isNilpotent
    exact inferInstance
  have hqodd : Odd (Nat.card (M ⧸ (S : Subgroup G).subgroupOf M)) := by
    rw [← Subgroup.index_eq_card]
    have hcard : Nat.card M = ((S : Subgroup G).subgroupOf M).index *
        Nat.card ↥((S : Subgroup G).subgroupOf M) := (Subgroup.index_mul_card _).symm
    have hcardS : Nat.card ↥((S : Subgroup G).subgroupOf M) = Nat.card ↥(S : Subgroup G) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
    rw [hcardS, Sylow.card_eq_multiplicity] at hcard
    by_contra hnodd
    have h2 : 2 ∣ ((S : Subgroup G).subgroupOf M).index := by
      rcases Nat.even_or_odd ((S : Subgroup G).subgroupOf M).index with h | h
      · exact even_iff_two_dvd.1 h
      · exact absurd h hnodd
    have hdvd : 2 ^ ((Nat.card G).factorization 2 + 1) ∣ Nat.card M := by
      rw [hcard, pow_succ, mul_comm (2 ^ (Nat.card G).factorization 2) 2]
      rcases h2 with ⟨k, hk⟩
      rw [hk]
      exact ⟨k, by ring⟩
    exact Nat.pow_succ_factorization_not_dvd (Nat.card_pos (α := G)).ne' Nat.prime_two
      (hdvd.trans (Subgroup.card_subgroup_dvd_card M))
  have hqsolv : Group.IsSolvable (M ⧸ (S : Subgroup G).subgroupOf M) :=
    CFSG.FeitThompson.isSolvable_of_odd_natCard _ hqodd
  exact Group.isSolvable_of_ker_le_range ((S : Subgroup G).subgroupOf M).subtype
    (QuotientGroup.mk' ((S : Subgroup G).subgroupOf M)) (by
      rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

end CFSG.GH74.Generic.S1

namespace CFSG.GH74.GLS.Stage2.Final.Thm4
open Subgroup
open CFSG
variable {X : Type} [Group X] [Finite X]

public theorem pPrimeCore_solvable : Group.IsSolvable ↥(pPrimeCore 2 X) :=
  CFSG.FeitThompson.isSolvable_of_odd_natCard _ (Nat.coprime_two_left.mp (pPrimeCore_coprime_card (p := 2) (G := X)))

end CFSG.GH74.GLS.Stage2.Final.Thm4
