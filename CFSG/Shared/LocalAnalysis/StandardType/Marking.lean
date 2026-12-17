module

public import CFSG.Yardstones.Md0ec50421ce4.Definitions
import CFSG.LocalAnalysis.StandardType.Marking

namespace CFSG.LocalAnalysis.GLTheoremA.S11
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {B : Subgroup G} {L : Subgroup G}

omit [Finite G] in
public theorem le_normalizer_of_innerDiag {B L : Subgroup G} (h : InnerDiagMarking B L) : B ≤ Subgroup.normalizer (L : Set G) := by
  obtain ⟨-, -, -, R, _, I, F, θ, -, -, hBN, -⟩ := CFSG.StandardType.Canonical.largeEvenMarking_exists h
  exact hBN

end CFSG.LocalAnalysis.GLTheoremA.S11
