module

public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoHS.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Extraspecial

public section

namespace CFSG.EvenSporadicStandard.HNRecog

open Subgroup

abbrev A5WrTwo : Type := alternatingGroup (Fin 5) ≀ᵣ Multiplicative (ZMod 2)

@[expose] def IsPlusExtraspecial (m : ℕ) {Γ : Type*} [Group Γ] (D : Subgroup Γ) : Prop :=
  CFSG.IsExtraspecial 2 ↥D ∧ Nat.card D = 2 ^ (1 + 2 * m) ∧
    ∃ E : Subgroup Γ, E ≤ D ∧ CFSG.Open.IsElemAbelian 2 E ∧ Nat.card E = 2 ^ (m + 1)

structure IsExtraspecialPlusByA5WrTwoWith (C : Type*) [Group C] (Q : Subgroup C) [Q.Normal] :
    Prop where
  plus : IsPlusExtraspecial 4 Q
  centralizer_le : centralizer (Q : Set C) ≤ Q
  quotient : Nonempty (C ⧸ Q ≃* A5WrTwo)

@[expose] def IsExtraspecialPlusByA5WrTwo (C : Type*) [Group C] : Prop :=
  ∃ (Q : Subgroup C) (_ : Q.Normal), IsExtraspecialPlusByA5WrTwoWith C Q

structure IsF5Type {G : Type} [Group G] (a z : G) : Prop where
  orderOf_a : orderOf a = 2
  orderOf_z : orderOf z = 2
  cent_a : ∃ E : Subgroup (centralizer ({a} : Set G)),
    TwoHS.IsF5Centralizer (centralizer ({a} : Set G)) E
  cent_z : IsExtraspecialPlusByA5WrTwo (centralizer ({z} : Set G))

end CFSG.EvenSporadicStandard.HNRecog

end

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G] {a : G} {z : G}

public theorem lines_not_isConj_one (h : IsF5Type a z) : ¬ IsConj a 1 := by
  intro hc
  have ha : a = 1 := isConj_one_left.mp hc
  have h2 : orderOf a = 2 := h.orderOf_a
  rw [ha, orderOf_one] at h2
  exact absurd h2 (by norm_num)

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem card_A5WrTwo_eq : Nat.card A5WrTwo = 7200 := by
  have : Finite (Multiplicative (ZMod 2)) := inferInstance
  rw [RegularWreathProduct.card]
  have h5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    norm_num
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [h5, h2]
  norm_num

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

public theorem perp_orderOf_of_isConj_a {a z : G} (h : IsF5Type a z) {x : G} (hx : IsConj a x) :
    orderOf x = 2 := by
  obtain ⟨c, hc⟩ := hx
  rw [← SemiconjBy.orderOf_eq (c : G) hc, h.orderOf_a]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G]

public theorem perp_orderOf_of_isConj_z {a z : G} (h : IsF5Type a z) {x : G} (hx : IsConj z x) :
    orderOf x = 2 := by
  obtain ⟨c, hc⟩ := hx
  rw [← SemiconjBy.orderOf_eq (c : G) hc, h.orderOf_z]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem oddInv_sq_eq_one {G : Type} [Group G] {a z x : G} (h : IsF5Type a z)
    (hx : IsConj a x) : x ^ 2 = 1 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hx
  rw [← hc, conj_pow, ← h.orderOf_a, pow_orderOf_eq_one]
  simp

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem a5Gbar_card_centralizer {Γ : Type*} [Group Γ] (e : Γ ≃* A5WrTwo)
    (u : Γ) : Nat.card (Subgroup.centralizer ({e u} : Set A5WrTwo)) =
      Nat.card (Subgroup.centralizer ({u} : Set Γ)) := by
  have hmap : (Subgroup.centralizer ({u} : Set Γ)).map e.toMonoidHom =
      Subgroup.centralizer ({e u} : Set A5WrTwo) := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq,
      MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← map_mul, ← map_mul, hz]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply, hy]
  rw [← hmap, Subgroup.card_map_of_injective e.injective]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.CSide

public theorem setupData_mem_commutator_iff {Γ : Type*} [Group Γ] (e : Γ ≃* A5WrTwo) (u : Γ) :
    u ∈ commutator Γ ↔ e u ∈ commutator A5WrTwo := by
  have hmap : (commutator Γ).map e.toMonoidHom = commutator A5WrTwo := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective]
  rw [← hmap, Subgroup.mem_map_equiv]
  simp

end CFSG.EvenSporadicStandard.HNRecog.CSide

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem card_centralizer_one_A5WrTwo :
    Nat.card ↥(Subgroup.centralizer ({1} : Set A5WrTwo)) = 7200 := by
  have htop : Subgroup.centralizer ({1} : Set A5WrTwo) = ⊤ := by
    rw [Subgroup.centralizer_eq_top_iff_subset]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Subgroup.mem_center_iff.mpr fun g => by simp
  rw [htop, Subgroup.card_top, card_A5WrTwo_eq]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G] {a : G} {z : G}

public theorem lines_ne_one_of_isConj_a (h : IsF5Type a z) {x : G} (hx : IsConj a x) :
    x ≠ 1 := by
  intro hx1
  have h2 : orderOf x = 2 := perp_orderOf_of_isConj_a h hx
  rw [hx1, orderOf_one] at h2
  exact absurd h2 (by norm_num)

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem card_eq_of_isExtraspecialPlusByA5WrTwo {C : Type} [Group C]
    (h : IsExtraspecialPlusByA5WrTwo C) : Nat.card C = 2 ^ 9 * 7200 := by
  obtain ⟨Q, hQ, hw⟩ := h
  have := hQ
  have hQcard : Nat.card Q = 2 ^ 9 := by
    have hcard := hw.plus.2.1
    norm_num at hcard ⊢
    exact hcard
  have hquot : Nat.card (C ⧸ Q) = 7200 := by
    obtain ⟨e⟩ := hw.quotient
    rw [Nat.card_congr e.toEquiv, card_A5WrTwo_eq]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Q, hquot, hQcard, Nat.mul_comm]

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG.EvenSporadicStandard.HNRecog.Section3
open CFSG.EvenSporadicStandard.HNRecog
variable {G : Type} [Group G] {a : G} {z : G}

public theorem lines_sq_eq_one (h : IsF5Type a z) {x : G} (hx : IsConj a x) : x ^ 2 = 1 := by
  have h2 : orderOf x = 2 := perp_orderOf_of_isConj_a h hx
  simpa [h2] using pow_orderOf_eq_one x

end CFSG.EvenSporadicStandard.HNRecog.Section3
