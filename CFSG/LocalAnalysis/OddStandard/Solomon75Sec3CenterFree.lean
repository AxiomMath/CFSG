module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec3Broad
public import CFSG.Sporadic.McL.Simple
public import CFSG.Sporadic.Ly.Primitive
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa

public section

namespace CFSG.OddStandard.Solomon75

open Subgroup CFSG

theorem mcLLyCenterFree :
    McLLyCenterFree := by
  intro Q _ hQ
  rcases hQ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have h : IsSimpleGroup Blueprint.NativeSporadic.McL := Sporadic.McL.isSimpleGroup_McL
    have : IsSimpleGroup Q := @MulEquiv.isSimpleGroup _ _ _ _ h e
    refine center_eq_bot_of_isSimpleGroup_of_not_prime ?_
    rw [Nat.card_congr e.toEquiv, Sporadic.McL.card_McL]
    norm_num
  · have h : IsSimpleGroup Blueprint.NativeSporadic.Ly := Sporadic.Ly.isSimpleGroup_Ly
    have : IsSimpleGroup Q := @MulEquiv.isSimpleGroup _ _ _ _ h e
    refine center_eq_bot_of_isSimpleGroup_of_not_prime ?_
    rw [Nat.card_congr e.toEquiv, Sporadic.Ly.card_Ly']
    norm_num

theorem solLemma31 : SolLemma31 :=
  solLemma31_of_centerFree mcLLyCenterFree

end CFSG.OddStandard.Solomon75
