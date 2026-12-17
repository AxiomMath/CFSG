module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import CFSG.Mathlib.Data.ZMod.Defs
import Lean.Elab.Tactic.Omega.MinNatAbs

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big.QuatAutH
open QuaternionGroup
variable {n : ℕ}

public theorem mul_self_eq_one_iff [NeZero n] (w : QuaternionGroup n) :
    w * w = 1 ↔ w = a 0 ∨ w = a n := by
  rcases w with i | i
  · rw [a_mul_a, one_def, a.injEq, add_self_eq_zero_iff, a.injEq, a.injEq]
  · rw [xa_mul_xa, one_def, a.injEq, add_sub_cancel_right]
    simp only [reduceCtorEq, or_self, iff_false]
    exact n_ne_zero

end CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big.QuatAutH

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec8.Basic
open QuaternionGroup
variable {m : ℕ} [NeZero m]

public theorem sq_eq_one_iff (x : QuaternionGroup m) : x * x = 1 ↔ x = 1 ∨ x = a (m : ZMod (2 * m)) := by
  cases x with
  | a i =>
    rw [a_mul_a]
    have h1 : (1 : QuaternionGroup m) = a 0 := rfl
    rw [h1]
    simp only [a.injEq]
    exact add_self_eq_zero_iff i
  | xa i =>
    rw [xa_mul_xa]
    constructor
    · intro h
      exfalso
      have h' : (a ((m : ZMod (2 * m)) + i - i) : QuaternionGroup m) = a 0 := h
      have h'' := a.inj h'
      apply n_ne_zero (n := m)
      simpa using h''
    · rintro (h | h) <;> cases h

end CFSG.GH74.GLS.Stage1.Thm3.Sec8.Basic

namespace CFSG.CGT.PushingUpLit.SolKNA.R4

public theorem xa_conj_a {n : ℕ} (j k : ZMod (2 * n)) :
    QuaternionGroup.xa j * QuaternionGroup.a k * (QuaternionGroup.xa j)⁻¹ =
      (QuaternionGroup.a k : QuaternionGroup n)⁻¹ := by
  rw [show (QuaternionGroup.xa j : QuaternionGroup n)⁻¹ =
      QuaternionGroup.xa ((n : ZMod (2 * n)) + j) from rfl,
    show (QuaternionGroup.a k : QuaternionGroup n)⁻¹ = QuaternionGroup.a (-k) from rfl,
    QuaternionGroup.xa_mul_a, QuaternionGroup.xa_mul_xa]
  congr 1
  rw [show (n : ZMod (2 * n)) + ((n : ZMod (2 * n)) + j) - (j + k) =
      ((n : ZMod (2 * n)) + (n : ZMod (2 * n))) - k by ring, half_modulus_add_self, zero_sub]

end CFSG.CGT.PushingUpLit.SolKNA.R4

namespace CFSG.ClassicalInvolution.Q3.TL4.LinkDisc.B2b
open QuaternionGroup
variable {n : ℕ}

public theorem quat_a_n_ne_one [NeZero n] : (a n : QuaternionGroup n) ≠ 1 := by
  rw [one_def, Ne, a.injEq]
  exact n_ne_zero

end CFSG.ClassicalInvolution.Q3.TL4.LinkDisc.B2b
