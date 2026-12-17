module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.NatCard
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

public section

namespace CFSG.OddStandard.SmallF3.L33

private noncomputable def comapToConjActEquiv {G : Type*} [Group G]
    (H : Subgroup (ConjAct G)) :
    ↥(H.comap (ConjAct.toConjAct (G := G)).toMonoidHom) ≃ ↥H where
  toFun x := ⟨ConjAct.toConjAct x.1, by simpa using (Subgroup.mem_comap.mp x.2)⟩
  invFun y := ⟨ConjAct.ofConjAct y.1, by
    rw [Subgroup.mem_comap]
    simp⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

theorem isConj_of_card_mul_card_centralizer {G : Type*} [Group G] [Finite G] (S : Set G)
    (hS : ∀ g s, s ∈ S → g * s * g⁻¹ ∈ S) {a : G} (ha : a ∈ S)
    (hcard : Nat.card S * Nat.card (Subgroup.centralizer ({a} : Set G)) = Nat.card G)
    {b : G} (hb : b ∈ S) : IsConj a b := by
  classical
  let C : Set G := {b : G | IsConj a b}
  have hCcard : Nat.card C * Nat.card (Subgroup.centralizer ({a} : Set G)) = Nat.card G :=
    card_isConj_mul_card_centralizer a
  have hcne : Nat.card (Subgroup.centralizer ({a} : Set G)) ≠ 0 := by
    have : Nonempty ↥(Subgroup.centralizer ({a} : Set G)) := ⟨1⟩
    exact Nat.card_pos.ne'
  have hCards : Nat.card C = Nat.card S := by
    refine mul_right_cancel₀ hcne ?_
    rw [hCcard, hcard]
  have hsub : C ⊆ S := by
    intro x hx
    have hx' : IsConj a x := by simpa only [C, Set.mem_ofPred_eq] using hx
    obtain ⟨g, hg⟩ := isConj_iff.mp hx'
    rw [← hg]
    exact hS g a ha
  have hCS : C = S :=
    Set.Finite.eq_of_subset_of_card_le S.toFinite hsub (le_of_eq hCards.symm)
  have hbC : b ∈ C := by rwa [hCS]
  simpa only [C, Set.mem_ofPred_eq] using hbC

end CFSG.OddStandard.SmallF3.L33
