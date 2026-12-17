module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.FiniteFieldPrimeOrderFixedSubfield
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic
import CFSG.Mathlib.FieldTheory.Fixed

namespace CFSG
end CFSG
open CFSG

/-!
# Square classes in an odd-prime fixed-field extension

A quadratic subextension cannot lie inside an extension of odd prime degree.
Hence an element of the fixed subfield is a square upstairs exactly when it
is already a square downstairs.
-/

noncomputable section

namespace CFSG.GorensteinWalter

open Polynomial

universe u

/-- In the fixed field of an odd prime-order automorphism, the inclusion into
`K` reflects square classes. -/
public theorem fixedSubfield_isSquare_iff
    (K : Type u) [Field K] [Finite K]
    (sigma : K ≃+* K) (p : ℕ) (hp : p.Prime) (hpodd : Odd p)
    (hord : orderOf sigma = p)
    (x : FixedPoints.subfield (Subgroup.zpowers sigma) K) :
    IsSquare (x : K) ↔ IsSquare x := by
  constructor
  · intro hxK
    by_contra hxR
    exact nonsquare_of_mem_fixedSubfield K sigma p hp hpodd hord
      (x : K) x.2 hxR hxK
  · rintro ⟨y, hy⟩
    refine ⟨(y : K), ?_⟩
    exact congrArg (fun z : FixedPoints.subfield (Subgroup.zpowers sigma) K =>
      (z : K)) hy

end CFSG.GorensteinWalter
