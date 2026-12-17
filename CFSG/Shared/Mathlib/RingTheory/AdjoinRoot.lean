module

public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Field.ZMod

namespace CFSG.Certificates.Fi22Kill

public theorem testBit_one_pos {j : ℕ} (hj : 0 < j) : (1 : ℕ).testBit j = false :=
  Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))

end CFSG.Certificates.Fi22Kill

namespace CFSG.AGLEmbedding.ToralCensus
open Polynomial
open Module
variable {K : Type} [Field K] [Finite K] {h : K[X]} [Fact (Irreducible h)]

public theorem finite_adjoinRoot : Finite (AdjoinRoot h) := by
  have : Module.Finite K (AdjoinRoot h) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible h).ne_zero).finite
  exact Module.finite_of_finite K

end CFSG.AGLEmbedding.ToralCensus
