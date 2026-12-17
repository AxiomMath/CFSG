module

public import CFSG.Foundations.Basic
public import CFSG.Open.Defs
import CFSG.LocalAnalysis.ComponentClassification.Quasisimple
import CFSG.Milestones.OO_odd_order_solvable

namespace CFSG.LocalAnalysis.GLTheoremA.I113

public theorem two_dvd_card_of_quasisimple {K : Type*} [Group K] [Finite K]
    (hK : CFSG.Open.IsQuasisimple K) : 2 ∣ Nat.card K := by
  by_contra h
  have hodd : Odd (Nat.card K) := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 h)
  have : Group.IsSolvable K := CFSG.Milestones.odd_order_solvable hodd
  have : Nontrivial K := ComponentClassification.Quasisimple.nontrivial hK
  have : Group.IsPerfect K := ⟨hK.1⟩
  exact Group.IsPerfect.not_isSolvable K ‹_›

end CFSG.LocalAnalysis.GLTheoremA.I113

namespace CFSG.EvenSporadicStandard.Induction.Hyp
open Subgroup

public theorem oddCore_le_center {X : Type} [Group X] [Finite X]
    (hq : CFSG.IsQuasisimple X) : CFSG.oddCore X ≤ center X := by
  rcases CFSG.LocalCores.quasisimple_normal_subgroups hq (inferInstance : (CFSG.oddCore X).Normal)
    with htop | hle
  · exfalso
    have hodd : Odd (Nat.card X) := by
      have h1 := ClassicalInvolution.QuaternionStructure.odd_natCard_oddCore X
      rw [htop, Subgroup.card_top] at h1
      exact h1
    have hsolv := CFSG.Milestones.odd_order_solvable hodd
    have : Group.IsPerfect X := hq.1
    have hsub : Subsingleton X := by
      by_contra hns
      rw [not_subsingleton_iff_nontrivial] at hns
      exact Group.IsPerfect.not_isSolvable X hsolv
    obtain ⟨a, b, hab⟩ := hq.2.2
    obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
    exact hab (by rw [Subsingleton.elim a' b'])
  · exact hle

end CFSG.EvenSporadicStandard.Induction.Hyp
