module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Algebra.QuadraticAlgebra.Basic`

Lemmas about notions from `Mathlib.Algebra.QuadraticAlgebra.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem k328r7p_omega_ne_one (F : Type) [Field F] :
    (QuadraticAlgebra.omega : QuadraticAlgebra F 1 1) ≠ 1 := by
  intro h
  have this := congrArg QuadraticAlgebra.im h
  have h1 : QuadraticAlgebra.im (QuadraticAlgebra.omega : QuadraticAlgebra F 1 1) = 1 := rfl
  have h0 : QuadraticAlgebra.im (1 : QuadraticAlgebra F 1 1) = 0 := rfl
  have hthis : (1 : F) = 0 := by rw [h1, h0] at this; exact this
  exact one_ne_zero hthis

open scoped Matrix in
open QuadraticAlgebra in
theorem k328r7p_omega_ne_zero (F : Type) [Field F] :
    (ω : QuadraticAlgebra F 1 1) ≠ 0 := by
  intro h
  have him := congrArg QuadraticAlgebra.im h
  rw [QuadraticAlgebra.im_omega, QuadraticAlgebra.im_zero] at him
  exact one_ne_zero (α := F) him

end CFSG
