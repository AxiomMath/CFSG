module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
import CFSG.Mathlib.Combinatorics.Additive.FreimanHom

namespace CFSG.RankThree.PartOne.KFR4.Signs
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {p : ℕ}

public theorem zmod_mul_ne_zero (hp : p.Prime) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 := fun h => (zmod_mul_eq_zero hp h).elim ha hb

end CFSG.RankThree.PartOne.KFR4.Signs
