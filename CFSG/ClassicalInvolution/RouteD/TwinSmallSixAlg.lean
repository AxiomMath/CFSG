module

public import CFSG.ClassicalInvolution.RouteD.GapsFrLie
public import CFSG.ClassicalInvolution.RouteD.GapsFrSpin

public section

namespace CFSG.ClassicalInvolution.RouteD.TwinSmall

open CFSG.ClassicalInvolution.Models.OrthogonalPairs CFSG.ClassicalGroups.Orthogonal QuadraticMap
open CFSG.LieType.Universal.Spin CFSG.LieType.Universal.Spin.Twisted
open CFSG.ClassicalInvolution.RouteD.Gaps
open scoped MatrixGroups

section Eigen

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} {m : ℕ}

end Eigen

section Classify

variable {F : Type} [Field F] {b c : F} {n : ℕ}

section Frame

variable (b c)

end Frame

end Classify

end CFSG.ClassicalInvolution.RouteD.TwinSmall
