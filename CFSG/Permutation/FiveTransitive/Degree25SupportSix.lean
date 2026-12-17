module

import CFSG.Permutation.FiveTransitive.Degree25SevenCycle
public import CFSG.Permutation.FiveTransitive.Helpers
import CFSG.Mathlib.GroupTheory.Perm.List

public section

namespace CFSG

namespace FiveTransitive.Degree25

open MulAction SubMulAction Subgroup
open Equiv

namespace FiniteChecks

private def sourceTuple : Fin 5 → Fin 25 :=
  ![0, 1, 2, 3, 7]

private def tripleSwap : Perm (Fin 25) :=
  List.formPerm [0, 1] * List.formPerm [2, 3] *
    List.formPerm [4, 5]

private def comparisonTripleSwap (x y : Fin 25) : Perm (Fin 25) :=
  List.formPerm [0, 1] * List.formPerm [2, 3] *
    List.formPerm [x, y]

private theorem tripleSwap_cycleType :
    tripleSwap.cycleType = {2, 2, 2} := by
  unfold tripleSwap
  rw [Perm.Disjoint.cycleType_mul (by unfold Perm.Disjoint; decide)]
  rw [Perm.Disjoint.cycleType_mul (by unfold Perm.Disjoint; decide)]
  rw [(List.isCycle_formPerm (by decide : ([0, 1] : List (Fin 25)).Nodup) (by norm_num)).cycleType,
    (List.isCycle_formPerm (by decide : ([2, 3] : List (Fin 25)).Nodup) (by norm_num)).cycleType,
    (List.isCycle_formPerm (by decide : ([4, 5] : List (Fin 25)).Nodup) (by norm_num)).cycleType]
  decide

private theorem tripleSwap_difference_small :
    ∀ x y : Fin 25, 5 ≤ x.val → 5 ≤ y.val → x ≠ y →
      let w := tripleSwap * (comparisonTripleSwap x y)⁻¹
      w ≠ 1 ∧ w.supportFinset.card ≤ 5 := by
  decide

private def doubleThreeCycle : Perm (Fin 25) :=
  List.formPerm [0, 1, 2] * List.formPerm [3, 4, 5]

private def comparisonDoubleThreeCycle (x y : Fin 25) : Perm (Fin 25) :=
  List.formPerm [0, 1, 2] * List.formPerm [3, x, y]

private theorem doubleThreeCycle_cycleType :
    doubleThreeCycle.cycleType = {3, 3} := by
  unfold doubleThreeCycle
  rw [Perm.Disjoint.cycleType_mul (by unfold Perm.Disjoint; decide)]
  rw [(List.isCycle_formPerm (by decide : ([0, 1, 2] : List (Fin 25)).Nodup) (by norm_num)).cycleType,
    (List.isCycle_formPerm (by decide : ([3, 4, 5] : List (Fin 25)).Nodup) (by norm_num)).cycleType]
  decide

private theorem doubleThreeCycle_difference_small :
    ∀ x y : Fin 25, 5 ≤ x.val → 5 ≤ y.val → x ≠ y →
      let w := doubleThreeCycle *
        (comparisonDoubleThreeCycle x y)⁻¹
      w ≠ 1 ∧ w.supportFinset.card ≤ 5 := by
  decide

end FiniteChecks

private theorem alternatingGroup_le_of_tripleSwap_mem
    (P : Subgroup (Equiv.Perm (Fin 25)))
    (h5 : ∀ a b : Fin 5 → Fin 25,
      Function.Injective a → Function.Injective b →
      ∃ g : P, ∀ i, g • a i = b i)
    (hg : FiniteChecks.tripleSwap ∈ P) :
    alternatingGroup (Fin 25) ≤ P := by
  classical
  obtain ⟨p, hp0, hp1, hp2, hp3, hp7⟩ :=
    FiveTransitive.Degree25Seven.exists_controlled_conjugator P h5
  let x : Fin 25 := (p : Equiv.Perm (Fin 25)) 4
  let y : Fin 25 := (p : Equiv.Perm (Fin 25)) 5
  have hx : 5 ≤ x.val := by
    apply FiveTransitive.Degree25Seven.five_le_image_of_controlled_conjugator
      (p : Equiv.Perm (Fin 25)) hp0 hp1 hp2 hp3 hp7 <;> decide
  have hy : 5 ≤ y.val := by
    apply FiveTransitive.Degree25Seven.five_le_image_of_controlled_conjugator
      (p : Equiv.Perm (Fin 25)) hp0 hp1 hp2 hp3 hp7 <;> decide
  have hxy : x ≠ y :=
    (p : Equiv.Perm (Fin 25)).injective.ne (by decide)
  let h : Equiv.Perm (Fin 25) :=
    (p : Equiv.Perm (Fin 25)) * FiniteChecks.tripleSwap *
      (p : Equiv.Perm (Fin 25))⁻¹
  have hh : h = FiniteChecks.comparisonTripleSwap x y := by
    change
      (p : Equiv.Perm (Fin 25)) * FiniteChecks.tripleSwap *
          (p : Equiv.Perm (Fin 25))⁻¹ =
        FiniteChecks.comparisonTripleSwap x y
    rw [← Equiv.permCongr_eq_mul, FiniteChecks.tripleSwap,
      Equiv.permCongr_mul, Equiv.permCongr_mul,
      permCongr_formPerm, permCongr_formPerm,
      permCongr_formPerm]
    simp [FiniteChecks.comparisonTripleSwap, x, y,
      hp0, hp1, hp2, hp3]
  let w :=
    FiniteChecks.tripleSwap *
      (FiniteChecks.comparisonTripleSwap x y)⁻¹
  obtain ⟨hwNe, hwsupport⟩ :=
    FiniteChecks.tripleSwap_difference_small x y hx hy hxy
  have hwP : w ∈ P := by
    apply P.mul_mem hg
    apply P.inv_mem
    rw [← hh]
    exact P.mul_mem (P.mul_mem p.prop hg) (P.inv_mem p.prop)
  exact Helpers.alternatingGroup_le_of_nontrivial_card_support_le_five
    (Fin 25) P h5 (by norm_num) hwP hwNe hwsupport

private theorem alternatingGroup_le_of_doubleThreeCycle_mem
    (P : Subgroup (Equiv.Perm (Fin 25)))
    (h5 : ∀ a b : Fin 5 → Fin 25,
      Function.Injective a → Function.Injective b →
      ∃ g : P, ∀ i, g • a i = b i)
    (hg : FiniteChecks.doubleThreeCycle ∈ P) :
    alternatingGroup (Fin 25) ≤ P := by
  classical
  obtain ⟨p, hp0, hp1, hp2, hp3, hp7⟩ :=
    FiveTransitive.Degree25Seven.exists_controlled_conjugator P h5
  let x : Fin 25 := (p : Equiv.Perm (Fin 25)) 4
  let y : Fin 25 := (p : Equiv.Perm (Fin 25)) 5
  have hx : 5 ≤ x.val := by
    apply FiveTransitive.Degree25Seven.five_le_image_of_controlled_conjugator
      (p : Equiv.Perm (Fin 25)) hp0 hp1 hp2 hp3 hp7 <;> decide
  have hy : 5 ≤ y.val := by
    apply FiveTransitive.Degree25Seven.five_le_image_of_controlled_conjugator
      (p : Equiv.Perm (Fin 25)) hp0 hp1 hp2 hp3 hp7 <;> decide
  have hxy : x ≠ y :=
    (p : Equiv.Perm (Fin 25)).injective.ne (by decide)
  let h : Equiv.Perm (Fin 25) :=
    (p : Equiv.Perm (Fin 25)) *
      FiniteChecks.doubleThreeCycle *
      (p : Equiv.Perm (Fin 25))⁻¹
  have hh : h = FiniteChecks.comparisonDoubleThreeCycle x y := by
    change
      (p : Equiv.Perm (Fin 25)) *
          FiniteChecks.doubleThreeCycle *
          (p : Equiv.Perm (Fin 25))⁻¹ =
        FiniteChecks.comparisonDoubleThreeCycle x y
    rw [← Equiv.permCongr_eq_mul,
      FiniteChecks.doubleThreeCycle, Equiv.permCongr_mul,
      permCongr_formPerm, permCongr_formPerm]
    simp [FiniteChecks.comparisonDoubleThreeCycle, x, y,
      hp0, hp1, hp2, hp3]
  let w :=
    FiniteChecks.doubleThreeCycle *
      (FiniteChecks.comparisonDoubleThreeCycle x y)⁻¹
  obtain ⟨hwNe, hwsupport⟩ :=
    FiniteChecks.doubleThreeCycle_difference_small
      x y hx hy hxy
  have hwP : w ∈ P := by
    apply P.mul_mem hg
    apply P.inv_mem
    rw [← hh]
    exact P.mul_mem (P.mul_mem p.prop hg) (P.inv_mem p.prop)
  exact Helpers.alternatingGroup_le_of_nontrivial_card_support_le_five
    (Fin 25) P h5 (by norm_num) hwP hwNe hwsupport

theorem alternatingGroup_le_of_prime_order_support_six
    (X : Type) [Fintype X] [DecidableEq X]
    (P : Subgroup (Equiv.Perm X))
    (hcard : Fintype.card X = 25)
    (h5 : ∀ a b : Fin 5 → X, Function.Injective a → Function.Injective b →
      ∃ g : P, ∀ i, g • a i = b i)
    {g : Equiv.Perm X} (hg : g ∈ P)
    {q : ℕ} (hq : q.Prime) (hgorder : orderOf g = q)
    (hgsupport : g.supportFinset.card = 6) :
    alternatingGroup X ≤ P := by
  classical
  let e₀ : X ≃ Fin 25 := Fintype.equivFinOfCardEq hcard
  let g₁ : Equiv.Perm (Fin 25) := e₀.permCongr g
  have hg₁order : orderOf g₁ = q := by
    calc
      orderOf g₁ = orderOf g := e₀.permCongrHom.orderOf_eq g
      _ = q := hgorder
  have hg₁prime : (orderOf g₁).Prime := by
    rw [hg₁order]
    exact hq
  have hsupportMap :
      g₁.supportFinset = g.supportFinset.map e₀.toEmbedding := by
    ext y
    simp [g₁, Equiv.Perm.mem_supportFinset_iff,
      Equiv.permCongr_apply]
    constructor
    · intro h h'
      apply h
      rw [h', e₀.apply_symm_apply]
    · intro h h'
      apply h
      apply e₀.injective
      simpa using h'
  have hg₁support : g₁.supportFinset.card = 6 := by
    rw [hsupportMap, Finset.card_map, hgsupport]
  obtain ⟨m, hm⟩ :=
    Equiv.Perm.cycleType_prime_order hg₁prime
  have hsum := g₁.sum_cycleType
  rw [hm, Multiset.sum_replicate, nsmul_eq_mul,
    Nat.cast_id, hg₁order, hg₁support] at hsum
  have hqle : q ≤ 6 := by
    nlinarith [Nat.zero_le m]
  interval_cases q
  all_goals norm_num at hq
  · have hm' : m + 1 = 3 := by omega
    have hcycle :
        g₁.cycleType =
          FiniteChecks.tripleSwap.cycleType := by
      rw [hm, hg₁order, hm',
        FiniteChecks.tripleSwap_cycleType]
      norm_num
    apply FiveTransitive.Degree25Seven.alternatingGroup_le_of_cycleType_eq
      X P hcard h5 hg FiniteChecks.tripleSwap
    · simpa [e₀, g₁] using hcycle
    · exact alternatingGroup_le_of_tripleSwap_mem
  · have hm' : m + 1 = 2 := by omega
    have hcycle :
        g₁.cycleType =
          FiniteChecks.doubleThreeCycle.cycleType := by
      rw [hm, hg₁order, hm',
        FiniteChecks.doubleThreeCycle_cycleType]
      norm_num
    apply FiveTransitive.Degree25Seven.alternatingGroup_le_of_cycleType_eq
      X P hcard h5 hg FiniteChecks.doubleThreeCycle
    · simpa [e₀, g₁] using hcycle
    · exact alternatingGroup_le_of_doubleThreeCycle_mem
  · omega

end FiveTransitive.Degree25

end CFSG
