module

public import CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.Frame
import CFSG.LieType.Chevalley.GraphFixedF4GroupDescent

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.LangLevi
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
variable {τ : Tag} {K : Type} [Field K] [Finite K] {w : WeylGroup τ} (D : LangLevi τ K w)

public theorem Fr_bijective : Function.Bijective D.Fr := by
  have : IsAlgClosed D.L := IsAlgClosure.isAlgClosed K
  exact frobenius_bijective D.Fr D.hFr

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.LangLevi

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.LangLevi
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
variable {τ : Tag} {K : Type} [Field K] [Finite K] {w : WeylGroup τ} (D : LangLevi τ K w)

public theorem Fr_comp_algebraMap : D.Fr.comp (algebraMap K D.L) = algebraMap K D.L :=
  frobenius_comp_algebraMap D.Fr D.hFr

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.LangLevi
