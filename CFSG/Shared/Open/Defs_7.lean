module

public import CFSG.Open.Defs
import CFSG.Mathlib.Algebra.Homology.HasNoLoop

namespace CFSG.ClassicalInvolution.RouteD.TWR
open CFSG.Open

public theorem ordTwistedA_three_eq (q : ℕ) (hq : 1 ≤ q) : ordTwistedA 3 q =
    q ^ 6 * ((q ^ 2 - 1) * ((q ^ 3 + 1) * (q ^ 4 - 1))) / Nat.gcd 4 (q + 1) := by
  unfold ordTwistedA
  have : Finset.Icc 2 (3 + 1) = ({2, 3, 4} : Finset ℕ) := by decide
  rw [this, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_singleton, toNat_sq_sub q hq, toNat_cube_sub q, toNat_fourth_sub q hq]

end CFSG.ClassicalInvolution.RouteD.TWR
