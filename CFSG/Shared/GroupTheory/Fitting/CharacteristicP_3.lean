module

public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.GLTheoremB.GammaStarConj
import CFSG.GroupTheory.Fitting.CharacteristicP

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ} {X : Subgroup G}

omit [Finite G] in
public theorem InDelta.barX_isComponent {L : Subgroup G} (hL : GLAPComponent p X L) :
    IsComponent (barX p X L) := (isComponent_iff_open _).2 hL.2.2.1

end CFSG.HardMathSupport.Solomon.Coordinator
