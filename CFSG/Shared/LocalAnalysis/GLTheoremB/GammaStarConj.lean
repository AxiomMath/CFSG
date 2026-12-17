module

public import CFSG.Open.GLBDefs
public import CFSG.Yardstones.Md0ec50421ce4.Definitions
import CFSG.LocalAnalysis.GLTheoremB.GammaStarConj

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L84
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pQuot_conj (p : ℕ) (g : G) (J : Subgroup G) : Nonempty (PQuot p (GLBConj g J) ≃* PQuot p J) :=
  ⟨(conjQuotEquiv p g J).symm⟩

end CFSG.LocalAnalysis.GLTheoremA.S8.L84
