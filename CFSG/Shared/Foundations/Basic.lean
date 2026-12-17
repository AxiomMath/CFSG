module

public import CFSG.Foundations.Basic
public import Mathlib.Order.CompletePartialOrder
import CFSG.Mathlib.GroupTheory.Frattini

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

public lemma k89kf_normal_dichotomy {Q : Type} [Group Q] (h : CFSG.IsQuasisimple Q)
    (M : Subgroup Q) [M.Normal] : M ≤ Subgroup.center Q ∨ M = ⊤ := by
  obtain ⟨hperf, hsimple, -⟩ := h
  rcases hsimple.eq_bot_or_eq_top_of_normal
    (M.map (QuotientGroup.mk' (Subgroup.center Q))) with h0 | h1
  · left
    intro x hx
    have : QuotientGroup.mk' (Subgroup.center Q) x ∈ (⊥ : Subgroup (Q ⧸ Subgroup.center Q)) :=
      h0 ▸ ⟨x, hx, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp this)
  · right
    have hMZ : M ⊔ Subgroup.center Q = ⊤ := by
      have := Subgroup.comap_map_eq (QuotientGroup.mk' (Subgroup.center Q)) M
      rw [h1, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
      exact this.symm
    have hle : commutator Q ≤ M := by
      have e : commutator Q = ⁅M ⊔ Subgroup.center Q, M ⊔ Subgroup.center Q⁆ := by
        rw [hMZ]; rfl
      rw [e]
      have hn : (M ⊔ Subgroup.center Q).Normal := by rw [hMZ]; infer_instance
      rw [Subgroup.commutator_sup_right, Subgroup.commutator_center_left, sup_bot_eq,
        Subgroup.commutator_sup_left, Subgroup.commutator_center_right, sup_bot_eq]
      exact Subgroup.commutator_le_left M M
    have hperf' : commutator Q = ⊤ := Group.IsPerfect.commutator_eq_top
    rw [hperf'] at hle
    exact top_le_iff.mp hle

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.GH74.GLS.Stage2.Local.P34
open Subgroup
open CFSG
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem generalizedFitting_eq_layer (hF : fittingSubgroup Y = ⊥) : generalizedFitting Y = layer Y := by
  rw [generalizedFitting, hF, bot_sup_eq]

end CFSG.GH74.GLS.Stage2.Local.P34

namespace CFSG.CGT.PushingUpLit.CGT6.Nine7
open CFSG (conjugate)
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conjugate_iSup {ι : Sort*} (X : ι → Subgroup G) (g : G) :
    conjugate (⨆ i, X i) g = ⨆ i, conjugate (X i) g :=
  Subgroup.map_iSup _ _

end CFSG.CGT.PushingUpLit.CGT6.Nine7

namespace CFSG.ComponentClassification.GrSLit.L34R
open CFSG
open Subgroup
variable {Q : Type} [Group Q] [Finite Q]

public theorem pPrimeCore_eq_bot (hQ : IsQuasisimple Q) (hZ : IsPGroup 2 (center Q))
    (h2 : 2 ∣ Nat.card Q) : pPrimeCore 2 Q = ⊥ := by
  have hodd : Odd (Nat.card (pPrimeCore 2 Q)) := Nat.coprime_two_left.mp pPrimeCore_coprime_card
  rcases LocalCores.quasisimple_normal_subgroups hQ
      (inferInstance : (pPrimeCore 2 Q).Normal) with h | h
  · exfalso
    rw [h, card_top] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
  · rw [eq_bot_iff]
    intro x hx
    rw [mem_bot]
    obtain ⟨k, hk⟩ := hZ ⟨x, h hx⟩
    have h1 : orderOf x ∣ 2 ^ k := by
      apply orderOf_dvd_of_pow_eq_one
      have := congrArg Subtype.val hk
      simpa using this
    have h2' : orderOf x ∣ Nat.card (pPrimeCore 2 Q) := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : pPrimeCore 2 Q)
      rwa [Subgroup.orderOf_mk] at this
    have hcop : Nat.Coprime (2 ^ k) (Nat.card (pPrimeCore 2 Q)) :=
      Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)
    exact orderOf_eq_one_iff.mp
      (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 hcop) h2')

end CFSG.ComponentClassification.GrSLit.L34R

namespace CFSG.RankThree.PartOne.OddCore37
open CFSG
open scoped commutatorElement
variable {G : Type*} {G' : Type*} [Group G] [Group G']

public theorem inSubgroup_frattini_map (f : G →* G') (hf : Function.Injective f) (D : Subgroup G) :
    inSubgroup frattini (D.map f) = (inSubgroup frattini D).map f := by
  unfold inSubgroup
  rw [← map_frattini_mulEquiv (D.equivMapOfInjective f hf), Subgroup.map_map, Subgroup.map_map]
  rfl

end CFSG.RankThree.PartOne.OddCore37
