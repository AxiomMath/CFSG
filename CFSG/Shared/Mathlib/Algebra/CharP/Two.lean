module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.CharP.Two

namespace CFSG
variable {K : Type} [Field K] [Finite K] [CharP K 2]

omit [Finite K] in
public theorem cast_odd_eq_one {N : ℕ} (hN : Odd N) : (N : K) = 1 := by
  obtain ⟨k, rfl⟩ := hN
  push_cast
  rw [CharTwo.two_eq_zero, zero_mul, zero_add]

end CFSG

namespace CFSG.RankThree.GF2n.Smith81
variable {K : Type} [Field K] [CharP K 2]

public theorem seg_two : (2 : K) = 0 := CharTwo.two_eq_zero

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.RankThree.GF2n.Smith81.MinuscT
variable {K : Type} [Field K] [CharP K 2]

public theorem add_self_eq_zero_of_charTwo {M : Type*} [AddCommGroup M] [Module K M] (x : M) : x + x = 0 := by
  rw [← two_smul K x, CharTwo.two_eq_zero, zero_smul]

end CFSG.RankThree.GF2n.Smith81.MinuscT

namespace CFSG.Quasithin.G11

public theorem g119geom_add_self {F : Type*} [Field F] [CharP F 2] {U : Type*} [AddCommGroup U]
    [Module F U] (u : U) : u + u = 0 := by
  rw [← two_smul F u, CharTwo.two_eq_zero, zero_smul]

end CFSG.Quasithin.G11

namespace CFSG
variable {K : Type} [Field K] [CharP K 2]

public theorem charTwo_neg (a : K) : -a = a := CharTwo.neg_eq a

end CFSG

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KFAE.OLThreeAdic
variable {F : Type*} {V : Type*} [Field F] [AddCommGroup V] [Module F V]

public theorem add_self_eq_zero_of_charTwo [CharP F 2] (x : V) : x + x = 0 := by
  rw [← two_smul F x, (CharTwo.two_eq_zero : (2 : F) = 0), zero_smul]

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KFAE.OLThreeAdic

namespace CFSG
variable {F : Type} [Field F] [CharP F 2]

public theorem add_self_K (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x

end CFSG

namespace CFSG

public theorem levi_add_self {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [CharP K 2] (x : V) : x + x = 0 := by
  rw [← two_smul K x, CharTwo.two_eq_zero, zero_smul]

end CFSG

namespace CFSG
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
public theorem char_two_cancel {x y : K} (h : x + y = 0) : x = y := by
  rw [eq_neg_of_add_eq_zero_left h, CharTwo.neg_eq]

end CFSG

namespace CFSG
variable {K : Type*} [Field K] [CharP K 2]

public theorem four_add_self (a : K) : a + a = 0 :=
  CharTwo.add_self_eq_zero a

end CFSG
