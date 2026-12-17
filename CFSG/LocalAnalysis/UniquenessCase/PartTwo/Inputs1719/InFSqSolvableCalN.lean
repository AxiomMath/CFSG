module

public import CFSG.LocalAnalysis.WeakClosure81.GF2RepsAsch5Bar
public import CFSG.LocalAnalysis.WeakClosure81.GF2RepsAsch5EF
public import CFSG.Quasithin.EmptyFaithful.S1422Basic

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open Subgroup CFSG.Quasithin CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22 (Bar2)

theorem inFSq_one_of_isSolvable_of_calNIn {Q : Type} [Group Q] [Finite Q] {H T M : Subgroup Q}
    (hT : CFSG.Quasithin.IsSylowIn 2 T H) (hU : calNIn H T = {M})
    (hH : Group.IsSolvable ↥H) : InFSq 1 H := by
  classical
  have : Group.IsSolvable ↥H := hH
  let Q' := Bar2 H
  have : Group.IsSolvable Q' := by
    dsimp only [Q']
    infer_instance
  have hO2 : CFSG.pCore 2 Q' = ⊥ := UniquenessCase.PartTwo.s13_pCore_bar_eq_bot H
  have hInE : CFSG.Quasithin.E1.InE 1 (⊤ : Subgroup Q') :=
    CFSG.Quasithin.E1.inE_one_top_of_isSolvable (Nat.card Q') Q' le_rfl inferInstance
  have hInEP : CFSG.LocalAnalysis.UniquenessCase.UC22.F12.InEP 1 (⊤ : Subgroup Q') :=
    inEP_top_of_inE hInE
  refine inF_top_of_inEP 1 hInEP ?_ hO2
  exact ⟨barImage H T, isSylowOf_two_iff_isSylowIn.mpr (isSylowIn_barImage hT),
    hasUniqueMaxOver_barImage hT hU⟩

end CFSG.LocalAnalysis.WeakClosure81

end
