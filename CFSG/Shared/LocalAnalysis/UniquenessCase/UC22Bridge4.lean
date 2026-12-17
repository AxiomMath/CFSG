module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.LocalAnalysis.UniquenessCase.UC22Bridge4

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveShort
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mBarGT_mono {M V₀ V : Subgroup G} {m n : ℕ} (h : MBarGT M V₀ V n) (hmn : m ≤ n) :
    MBarGT M V₀ V m :=
  uc22br4_mBarGT_mono M V₀ V h hmn

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveShort
