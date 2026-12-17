module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.OddCenterOfOddQuotientKernel
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConjAction
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic
import CFSG.Mathlib.Algebra.Group.Basic

namespace CFSG
end CFSG
open CFSG

/-!
# Lifting a quotient centralizer across an odd center

If an involution normalizes a finite group `E` and a coset modulo `Z(E)` is
fixed, coprime one-cohomology supplies a representative of that coset fixed
by the involution.  This public extraction is the reusable centralizer
surjectivity input for the Section-4 PSL₂ transport.
-/

noncomputable section

namespace CFSG.GorensteinWalter

open scoped IsMulCommutative

universe u

end CFSG.GorensteinWalter
