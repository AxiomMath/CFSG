module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Rows.LamLike2
public import CFSG.LocalAnalysis.EvenSporadicStandard.Induction.Rows.CoverLift
public import CFSG.Sporadic.Schreier.ONOuterData
public import CFSG.Sporadic.SuzOddCore.CTIFirst

public section

set_option linter.unusedSectionVars false

namespace CFSG.EvenSporadicStandard.Induction

open Subgroup CFSG.EvenSporadicStandard CFSG.EvenSporadicStandard.Solomon78
  CFSG.Blueprint.NativeSporadic CFSG.Sporadic.SuzOddCore CFSG.ONSchreier Cover

section Suz

@[expose] def SuzK2FixedNotLam2 : Prop :=
  ∀ (K₂ : Type) [Group K₂] [Finite K₂], Group.IsPerfect K₂ →
    Nonempty ((K₂ ⧸ center K₂) ≃* (↥suzD ⧸ center ↥suzD)) → InvolutionFixesNotLam2 K₂ 8

end Suz

end CFSG.EvenSporadicStandard.Induction
