module

public import CFSG.Open.StandardComponentRecognitionMilestoneDefs
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG.ComponentClassification.GMS78
open Subgroup
open CFSG.Open
open scoped commutatorElement

public theorem odd_card_standardComponentOddCore' {H : Type*} [Group H] [Finite H] :
    Odd (Nat.card (standardComponentOddCore H)) := by
  classical
  have hbot : (⊥ : Subgroup H).Normal ∧ Odd (Nat.card (⊥ : Subgroup H)) :=
    ⟨inferInstance, by rw [card_bot]; decide⟩
  obtain ⟨M, -, hM⟩ := Finite.exists_le_maximal (α := Subgroup H)
    (p := fun N => N.Normal ∧ Odd (Nat.card N)) hbot
  have hle : ∀ N : Subgroup H, N.Normal → Odd (Nat.card N) → N ≤ M := by
    intro N hN hNo
    have : M.Normal := hM.prop.1
    have : N.Normal := hN
    have hsup := u3_odd_card_sup_of_normal hM.prop.1 hN hM.prop.2 hNo
    have heq := hM.eq_of_le ⟨inferInstance, hsup⟩ le_sup_left
    exact heq ▸ le_sup_right
  have hEq : standardComponentOddCore H = M :=
    le_antisymm (sSup_le fun N hN => hle N hN.1 hN.2)
      (RankTwoSporadic.le_standardComponentOddCore hM.prop.1 hM.prop.2)
  rw [hEq]
  exact hM.prop.2

end CFSG.ComponentClassification.GMS78
