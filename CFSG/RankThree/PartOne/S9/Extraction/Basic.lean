module

public import CFSG.RankThree.PartOne.S9.Defs
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

public section

namespace CFSG.RankThree.PartOne.Extract

open Subgroup CFSG

variable {H : Type*} [Group H]

theorem exists_minimal_commGen [Finite H] (A J W : Subgroup H)
    (hAW : A ≤ normalizer (W : Set H)) (hW : ⁅W, A⁆ = W) (hWJ : ¬ W ≤ J) :
    ∃ R : Subgroup H, R ≤ W ∧ A ≤ normalizer (R : Set H) ∧ ⁅R, A⁆ = R ∧ ¬ R ≤ J ∧
      ∀ U : Subgroup H, U < R → A ≤ normalizer (U : Set H) → ⁅U, A⁆ = U → U ≤ J := by
  classical
  let S : Set (Subgroup H) :=
    {Y | Y ≤ W ∧ A ≤ normalizer (Y : Set H) ∧ ⁅Y, A⁆ = Y ∧ ¬ Y ≤ J}
  obtain ⟨R, hRS, hRmin⟩ := (wellFounded_lt (α := Subgroup H)).has_min S ⟨W, le_rfl, hAW, hW, hWJ⟩
  refine ⟨R, hRS.1, hRS.2.1, hRS.2.2.1, hRS.2.2.2, fun U hUR hAU hUc => ?_⟩
  by_contra hUJ
  exact hRmin U ⟨hUR.le.trans hRS.1, hAU, hUc, hUJ⟩ hUR

theorem map_pCore_subtype_le {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (r : ℕ) :
    (pCore r N).map N.subtype ≤ pCore r G := by
  have hn : ((pCore r N).map N.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  exact le_sSup ⟨hn, (pCore_isPGroup).map N.subtype⟩

theorem inSubgroup_pCore_eq_inf {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (r : ℕ) :
    inSubgroup (pCore r) N = N ⊓ pCore r G := by
  refine le_antisymm (le_inf (map_subtype_le _) (map_pCore_subtype_le N r)) ?_
  set K : Subgroup G := N ⊓ pCore r G with hK
  have hKn : K.Normal := inferInstance
  have hKp : IsPGroup r K := pCore_isPGroup.to_le inf_le_right
  have hKN : K ≤ N := inf_le_left
  have hsubn : (K.subgroupOf N).Normal := hKn.subgroupOf N
  have hsubp : IsPGroup r (K.subgroupOf N) := hKp.of_equiv (subgroupOfEquivOfLe hKN).symm
  have hle : K.subgroupOf N ≤ pCore r N := le_sSup ⟨hsubn, hsubp⟩
  calc K = (K.subgroupOf N).map N.subtype := (map_subgroupOf_eq_of_le hKN).symm
    _ ≤ (pCore r N).map N.subtype := map_mono hle

theorem eq_of_isSylowOf_of_isPGroup [Finite H] {p : ℕ} (hp : p.Prime) {T S M : Subgroup H}
    (hT : IsSylowOf p T S) (hTM : T ≤ M) (hMS : M ≤ S) (hM : IsPGroup p M) : M = T := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨-, -, hidx⟩ := hT
  have hdvd : T.relIndex M ∣ T.relIndex S := by
    rw [← relIndex_mul_relIndex T M S hTM hMS]
    exact dvd_mul_right _ _
  have hcard : T.relIndex M * Nat.card (T ⊓ M : Subgroup H) = Nat.card M :=
    relIndex_mul_card T M
  rw [inf_eq_left.mpr hTM] at hcard
  obtain ⟨m, hm⟩ := hM.exists_card_eq
  have hdm : T.relIndex M ∣ p ^ m := by
    rw [← hm, ← hcard]
    exact dvd_mul_right _ _
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 hdm
  have hj0 : j = 0 := by
    by_contra hne
    apply hidx
    rw [hj] at hdvd
    exact (dvd_pow_self p hne).trans hdvd
  rw [hj0, pow_zero] at hj
  exact le_antisymm (relIndex_eq_one.mp hj) hTM

end CFSG.RankThree.PartOne.Extract
