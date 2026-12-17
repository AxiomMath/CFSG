module

public import CFSG.Sporadic.J2
public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.KInputs

open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

theorem j2AutCore_card_center {J : Type} [Group J] [Finite J]
    (hJ : IsSpor J .J2) : Nat.card J = 604800 ∧ center J = ⊥ := by
  obtain ⟨eJ⟩ := id hJ
  have hcardJ : Nat.card J = 604800 := by
    rw [Nat.card_congr eJ.toEquiv]
    exact CFSG.Sporadic.J2.card_J2
  refine ⟨hcardJ, ?_⟩
  have : IsSimpleGroup J := @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.J2.isSimpleGroup_J2 eJ
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (center J)).resolve_right fun ht => ?_
  have hprime : (Nat.card J).Prime :=
    (@Group.is_simple_iff_prime_card J _ (center_eq_top_iff.1 ht)).1 inferInstance
  rw [hcardJ] at hprime
  norm_num at hprime

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.KInputs
