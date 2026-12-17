module

public import CFSG.LocalAnalysis.SectionRank.NativeKGroup
public import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.Mathlib.GroupTheory.Coset.Card

public section

namespace CFSG.Assembly

open CFSG.Blueprint CFSG.SectionRank

theorem section_induction (C : GroupProp)
    (hK : ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], KProper C G → C G)
    (G : Type) [Group G] [Finite G] [IsSimpleGroup G] : C G := by
  suffices h : ∀ n, ∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G], Nat.card G = n → C G from
    h _ G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ _ hn
    refine hK G fun K L hKtop _ _ _ _ => ?_
    exact ih _ (hn ▸ card_section_lt hKtop _) (K ⧸ L.subgroupOf K) rfl

@[expose] def IsKProperCat (X : Type) [Group X] : Prop :=
  ∀ H : Subgroup X, H ≠ ⊤ → IsKGroupCat H

end CFSG.Assembly
