module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Interface
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

open CFSG.EvenSporadicStandard.HNRecog
open scoped commutatorElement

theorem card_inf_centralizer_of_isPlusExtraspecial {C : Type} [Group C] {Q : Subgroup C}
    (hQ : IsPlusExtraspecial 4 Q) {q : C} (hqQ : q ∈ Q) (hq : q ∉ centerOf Q) :
    Nat.card ↥(Q ⊓ Subgroup.centralizer ({q} : Set C)) = 2 ^ 8 := by
  have hExt : CFSG.IsExtraspecial 2 ↥Q := hQ.1
  have hcent : Nat.card (Subgroup.center ↥Q) = 2 := hExt.center_order_p
  have hcard : Nat.card ↥Q = 2 ^ 9 := by
    have hc := hQ.2.1
    norm_num at hc ⊢
    exact hc
  have : Finite ↥Q := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  have hcomm : _root_.commutator ↥Q ≤ Subgroup.center ↥Q := by
    rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
    have := hExt.quotient_elementary_abelian
    infer_instance
  have ha_not_cent : (⟨q, hqQ⟩ : ↥Q) ∉ Subgroup.center ↥Q := by
    intro hmem
    refine hq ?_
    rw [centerOf, Subgroup.mem_inf]
    refine ⟨hqQ, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have h := Subgroup.mem_center_iff.mp hmem ⟨y, hy⟩
    simpa using congrArg (fun t : ↥Q => (t : C)) h
  have hcent_card := card_centralizer_extraspecial hcent hcomm hcard ha_not_cent
  have hmap : Q ⊓ Subgroup.centralizer ({q} : Set C) =
      (Subgroup.centralizer ({(⟨q, hqQ⟩ : ↥Q)} : Set ↥Q)).map Q.subtype := by
    ext g
    constructor
    · intro hg
      refine Subgroup.mem_map_of_mem (f := Q.subtype)
        (K := Subgroup.centralizer ({(⟨q, hqQ⟩ : ↥Q)} : Set ↥Q))
        (x := ⟨g, hg.1⟩) ?_
      rw [Subgroup.mem_centralizer_singleton_iff]
      apply Subtype.ext
      exact Subgroup.mem_centralizer_singleton_iff.mp hg.2
    · intro hg
      obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.mp hg
      have hgval : (y : C) = g := hyg
      exact ⟨by rw [← hgval]; exact y.2, by
        rw [← hgval]
        have hy' := congrArg (fun t : ↥Q => (t : C))
          (Subgroup.mem_centralizer_singleton_iff.mp hy)
        exact Subgroup.mem_centralizer_singleton_iff.mpr hy'⟩
  rw [hmap, ← Nat.card_congr (Subgroup.equivMapOfInjective
    (Subgroup.centralizer ({(⟨q, hqQ⟩ : ↥Q)} : Set ↥Q))
    Q.subtype Subtype.coe_injective).toEquiv]
  exact hcent_card

end CFSG.EvenSporadicStandard.HNRecog.Section3
