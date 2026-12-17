module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs

namespace CFSG.HardMathSupport.Foote.SPLScalar
variable {K : Type*} [Field K] [CharP K 3]

public theorem three_eq_zero : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3

end CFSG.HardMathSupport.Foote.SPLScalar

namespace CFSG.Walter.Ree.Hopkins
variable {k : Type} [Field k] [CharP k 3]

public theorem three_eq_zero : (3 : k) = 0 := by exact_mod_cast CharP.cast_eq_zero k 3

end CFSG.Walter.Ree.Hopkins

namespace CFSG.RankThree.GF2n.Smith81.A5Cube
variable {K : Type*} [Field K]

public lemma two_eq_zero_K [CharP K 2] : (2 : K) = 0 := by
  exact_mod_cast CharP.cast_eq_zero K 2

end CFSG.RankThree.GF2n.Smith81.A5Cube

namespace CFSG
variable {k : Type*} [Field k]

public theorem neg_eq_self_charTwo [CharP k 2] {M : Type*} [AddCommGroup M] [Module k M] (x : M) :
    -x = x := by
  have : x + x = 0 := by
    rw [← two_smul k x, show (2 : k) = 0 from CharP.cast_eq_zero k 2, zero_smul]
  exact neg_eq_of_add_eq_zero_right this

end CFSG

namespace CFSG.LocalAnalysis.RankFourTheoremC.PPointP
variable {F : Type} [Field F] {p : ℕ}

public theorem ringChar_ne_two [CharP F p] (hp2 : p ≠ 2) : ringChar F ≠ 2 := by
  rw [ringChar.eq F p]
  exact hp2

end CFSG.LocalAnalysis.RankFourTheoremC.PPointP
