module

public import CFSG.LargeExtraspecial.S9Five
public import CFSG.LargeExtraspecial.S9OneMain

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.LargeExtraspecial.S9

open Subgroup Module QuadraticMap CFSG.RankThree.OrthogonalInvolutions
open CFSG.LargeExtraspecial.S4 CFSG.LargeExtraspecial.S6 CFSG.LargeExtraspecial.OrthoF2
open scoped commutatorElement

universe u

variable {G : Type u} [Group G] [Finite G] {S : Setting G} {g : G}

theorem mem_zpowers_subtype_iff {t : S.O} (htN : t ∈ Nbar S g t) (x : Nbar S g t) :
    x ∈ zpowers (⟨t, htN⟩ : Nbar S g t) ↔ (x : S.O) ∈ zpowers t := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext (by simpa using hk)⟩

theorem timmesfeld_9_5 (hCE : CentralExtInput.{u}) (H : Hyp4 S g) (hNo : NoA2 S g)
    (C : Cons311 S g) {t : S.O} (ht : t ∈ S.Lbar g) (ht1 : t ≠ 1) (hVQ : ¬ V S g t ≤ S.Qa g)
    (hSp : SpCase H C ht ht1 hVQ) (hA : S.Lbar g ⊓ Nbar S g t ≠ zpowers t) :
    IsExtraspecialPGroup 2 (Nbar S g t) := by
  have haQ := H.conj_mem
  obtain ⟨h, hh, hb⟩ := exists_pair H C ht ht1 hVQ
  have hNQ : NQHyp S g t := timmesfeld_6_5_nqHyp H C ht ht1 hVQ
    (pairGen_of_spCase H C ht ht1 hVQ hSp) (Nbar_eq_N0bar_of_spCase hCE H hNo C ht ht1 hVQ hSp)
    hh hb
  have htN := S5.mem_Nbar_self H ht
  have htt := mul_self_of_mem_Lbar S haQ ht
  have hto : orderOf t = 2 := orderOf_eq_prime (by rw [pow_two]; exact htt) ht1
  refine Quasithin.RonanF95.isExtraspecial_of_pairing (isPGroup_Nbar_of_spCase hCE H hNo C ht ht1 hVQ hSp)
    (Z := zpowers (⟨t, htN⟩ : Nbar S g t)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Nat.card_zpowers, Subgroup.orderOf_mk, hto]
  · rw [zpowers_le, mem_center_iff]
    intro y
    exact Subtype.ext (commute_of_mem_Rbar haQ (Nbar_le_Rbar y.2))
  · intro x y
    rw [mem_zpowers_subtype_iff, commutatorElement_def]
    exact hNQ.comm x x.2 y y.2
  · intro x
    rw [mem_zpowers_subtype_iff, Subgroup.coe_pow, pow_two]
    exact hNQ.sq x x.2
  · intro x hx
    rw [mem_zpowers_subtype_iff]
    exact mem_zpowers_of_mem_center hCE H hNo C ht ht1 hVQ hSp hh hb x.2 fun y hy =>
      congrArg Subtype.val (hx ⟨y, hy⟩)
  · by_contra hcon
    push Not at hcon
    apply hA
    refine le_antisymm (fun α hα => (mem_zpowers_subtype_iff htN ⟨α, hα.2⟩).mp
      (hcon ⟨α, hα.2⟩)) ?_
    rw [zpowers_le]
    exact ⟨ht, htN⟩

end CFSG.LargeExtraspecial.S9
