module

public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Computability.Reduce
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.NormNum.Prime

namespace CFSG
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

omit [FiniteDimensional (ZMod 2) V] in
public theorem neg_V (y : V) : -y = y :=
  neg_eq_of_add_eq_zero_left (by
    rw [← two_smul (ZMod 2) y, show (2 : ZMod 2) = 0 from rfl, zero_smul])

end CFSG
