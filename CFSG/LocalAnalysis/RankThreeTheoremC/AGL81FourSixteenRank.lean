module

import CFSG.LocalAnalysis.RankThreeTheoremC.AGL81FourSixteenPGroup
import CFSG.LocalAnalysis.SectionRank.Framework.SylowRank
public import CFSG.Open.LocalVocabulary
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.GroupTheory.Sylow

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.FourSixteen

open CFSG.Open Subgroup

variable {Y : Type*} [Group Y] [Finite Y] {p : ℕ} [hp : Fact p.Prime]

theorem three_le_pRank_centralizer_of_heis (hp2 : p ≠ 2) {N C : Subgroup Y} [N.Normal]
    [C.Normal] (hpN : p ∣ Nat.card N) (hNC : ¬ p ∣ Nat.card (N ⊓ C : Subgroup Y))
    (hrk : 3 ≤ Open.pRank p (⊤ : Subgroup Y))
    (hheis : ∀ E : Subgroup Y, Nat.card E = p ^ 3 → (∀ e ∈ E, e ^ p = 1) →
      (∃ a ∈ E, ∃ b ∈ E, a * b ≠ b * a) → E ⊓ C ≠ ⊥)
    {D : Subgroup Y} (hD : IsElemAbelian p D) (hDc : Nat.card D = p ^ 2) :
    3 ≤ Open.pRank p (centralizer (D : Set Y)) := by
  have hp1 := hp.out.one_lt
  have hDp : IsPGroup p D := IsPGroup.of_card hDc
  obtain ⟨P, hDP⟩ := hDp.exists_le_sylow
  have hPr : Open.pRank p (P : Subgroup Y) = Open.pRank p (⊤ : Subgroup Y) :=
    (CFSG.SectionRank.pRank_sylow P).1
  have hDcomm : ∀ a ∈ D, ∀ b ∈ D, a * b = b * a := fun a ha b hb => by
    simpa using congrArg Subtype.val (hD.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  by_cases hPC : (P : Subgroup Y) ⊓ C = ⊥
  ·
    obtain ⟨A, hAP, hA, hAc⟩ := CFSG.SectionRank.exists_pRank hp1 (P : Subgroup Y)
    have hAD : A ≤ centralizer (D : Set Y) := by
      intro a ha
      rw [mem_centralizer_iff]
      intro d hd
      by_contra hne
      obtain ⟨E, hEP, hEc, hEe, hEn⟩ := exists_heis_of_not_commute hp2 P.isPGroup (hDP hd)
        (hAP ha) (hD.2 d hd) (hA.2 a ha) hne
      refine hheis E hEc hEe hEn (eq_bot_iff.2 fun g hg => ?_)
      rw [← hPC]
      exact ⟨hEP hg.1, hg.2⟩
    calc 3 ≤ Open.pRank p (P : Subgroup Y) := hPr ▸ hrk
      _ ≤ Open.pRank p (centralizer (D : Set Y)) := CFSG.SectionRank.le_pRank hp1 hAD hA hAc
  have hPN : (P : Subgroup Y) ⊓ N ≠ ⊥ := sylow_inf_ne_bot_of_dvd P hpN
  have hcen : ∀ (K : Subgroup Y) [K.Normal], (P : Subgroup Y) ⊓ K ≠ ⊥ →
      ∃ z ∈ K, z ∈ centralizer ((P : Subgroup Y) : Set Y) ∧ orderOf z = p := by
    intro K _ hK
    have h1 := inf_centralizer_ne_bot' P.isPGroup inf_le_left (le_normalizer_inf_normal _ K) hK
    obtain ⟨z, hz, hzp⟩ := rcn_exists_orderOf_eq (P.isPGroup.to_le (inf_le_left.trans inf_le_left))
      h1
    exact ⟨z, hz.1.2, hz.2, hzp⟩
  obtain ⟨z₁, hz₁C, hz₁P, hz₁p⟩ := hcen C hPC
  obtain ⟨z₂, hz₂N, hz₂P, hz₂p⟩ := hcen N hPN
  have hz₂ : z₂ ∉ zpowers z₁ := by
    intro h
    have hz₂C : z₂ ∈ C := (zpowers_le.2 hz₁C) h
    exact hNC (hz₂p ▸ Subgroup.orderOf_dvd_natCard _ ⟨hz₂N, hz₂C⟩)
  by_cases hzD : z₁ ∈ D ∧ z₂ ∈ D
  ·
    set H := D ⊓ centralizer ((P : Subgroup Y) : Set Y)
    have hlt : zpowers z₁ < H := by
      refine lt_of_le_of_ne (zpowers_le.2 ⟨hzD.1, hz₁P⟩) fun h => hz₂ ?_
      rw [h]
      exact ⟨hzD.2, hz₂P⟩
    have hc1 := Subgroup.card_lt_of_lt hlt
    rw [Nat.card_zpowers, hz₁p] at hc1
    obtain ⟨j, hj⟩ := (IsPGroup.iff_card).1 (hDp.to_le (inf_le_left : H ≤ D))
    have hdvd : Nat.card H ∣ p ^ 2 := hDc ▸ Subgroup.card_dvd_of_le inf_le_left
    rw [hj] at hdvd hc1
    have hj2 : j ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hp1).1 hdvd
    have hj1 : 1 < j := (Nat.pow_lt_pow_iff_right hp1).1 (by simpa using hc1)
    have hHD : H = D := Subgroup.eq_of_le_of_card_ge inf_le_left (by
      rw [hDc, hj, show j = 2 by omega])
    have hPD : (P : Subgroup Y) ≤ centralizer (D : Set Y) := by
      intro g hg
      rw [mem_centralizer_iff]
      intro d hd
      rw [← hHD] at hd
      exact ((mem_centralizer_iff.1 hd.2) g hg).symm
    calc 3 ≤ Open.pRank p (P : Subgroup Y) := hPr ▸ hrk
      _ ≤ Open.pRank p (centralizer (D : Set Y)) := CFSG.SectionRank.pRank_mono hp1 hPD
  obtain ⟨z, hzP, hzp, hzD'⟩ : ∃ z, z ∈ centralizer ((P : Subgroup Y) : Set Y) ∧
      orderOf z = p ∧ z ∉ D := by
    by_cases h1 : z₁ ∈ D
    · exact ⟨z₂, hz₂P, hz₂p, fun h2 => hzD ⟨h1, h2⟩⟩
    · exact ⟨z₁, hz₁P, hz₁p, h1⟩
  have hzd : ∀ d ∈ D, d * z = z * d := fun d hd => (mem_centralizer_iff.1 hzP d (hDP hd))
  set s : Set Y := (D : Set Y) ∪ {z}
  have hcomm : s.Pairwise Commute := by
    rintro a (ha | rfl) b (hb | rfl) -
    · exact hDcomm a ha b hb
    · exact hzd a ha
    · exact (hzd b hb).symm
    · exact Commute.refl _
  have hexp : ∀ a ∈ s, a ^ p = 1 := by
    rintro a (ha | rfl)
    · exact hD.2 a ha
    · rw [← hzp, pow_orderOf_eq_one]
  set D' := closure s
  have hD'e : IsElemAbelian p D' :=
    ⟨isMulCommutative_closure hcomm, fun x hx => pow_eq_one_of_mem_closure hcomm hexp hx⟩
  have hD'C : D' ≤ centralizer (D : Set Y) := by
    rw [closure_le]
    rintro a (ha | rfl)
    · exact mem_centralizer_iff.2 fun d hd => hDcomm d hd a ha
    · exact mem_centralizer_iff.2 fun d hd => hzd d hd
  have hDD' : D < D' := by
    refine lt_of_le_of_ne (fun d hd => subset_closure (Or.inl hd)) fun h => hzD' ?_
    rw [h]
    exact subset_closure (Or.inr rfl)
  have hD'p : IsPGroup p D' := fun x => ⟨1, Subtype.ext (by simpa using hD'e.2 _ x.2)⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hD'p
  have hlt := Subgroup.card_lt_of_lt hDD'
  rw [hDc, hk] at hlt
  have hk3 : 3 ≤ k := by
    have := (Nat.pow_lt_pow_iff_right hp1).1 hlt
    omega
  exact hk3.trans (CFSG.SectionRank.le_pRank hp1 hD'C hD'e hk)

end CFSG.LocalAnalysis.RankThreeTheoremC.FourSixteen
