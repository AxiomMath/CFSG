module

public import Certificates.Data.Kernel.Misc.Base
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.NeZero
import Mathlib.Basic.IsEmpty.Defs

namespace CFSG.KC.Misc.Sp6.Snd
open CFSG.KC.Ord
open CFSG.KC.Misc

public theorem allLL_eq_true {L : List (List ℕ)} {f : List ℕ → Bool} :
    allLL L f = true ↔ ∀ x ∈ L, f x = true := by
  induction L with
  | nil => simp [show allLL [] f = true from rfl]
  | cons x t ih =>
    rw [show allLL (x :: t) f = andB (f x) (allLL t f) from rfl, KS.SlpPc.slw_and, ih]
    constructor
    · rintro ⟨h1, h2⟩ y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1
      · exact h2 y hy
    · intro h
      exact ⟨h x (by simp), fun y hy => h y (by simp [hy])⟩

end CFSG.KC.Misc.Sp6.Snd
