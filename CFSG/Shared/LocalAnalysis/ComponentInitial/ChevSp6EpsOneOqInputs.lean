module

public import CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOneOqDataKill
public import CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOneOqInputs
public import Certificates.Data.Kernel.Misc.Oq
import Mathlib.Algebra.GroupWithZero.Nat

namespace CFSG.KC.Misc.Oq
open CFSG.KC.Ord
open CFSG.KC.Misc

public theorem eMemK_iff {x : ℕ} {L : List ℕ} : memK x L = true ↔ x ∈ L := by
  induction L with
  | nil =>
    refine ⟨fun h => ?_, fun h => absurd h List.not_mem_nil⟩
    change false = true at h
    exact absurd h (by decide)
  | cons y t ih =>
    change orB (Nat.beq y x) (memK x t) = true ↔ _
    rw [List.mem_cons, ← ih]
    cases h : Nat.beq y x
    · have hne : x ≠ y := fun e => Nat.ne_of_beq_eq_false h e.symm
      change memK x t = true ↔ _
      simp [hne]
    · have he : x = y := (Nat.eq_of_beq_eq_true h).symm
      change true = true ↔ _
      simp [he]

end CFSG.KC.Misc.Oq

namespace CFSG.KC.Misc.Oq
open CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOne
open CFSG.KC.Misc

public theorem unpack6_omK : unpack6 omK = omT := by decide +kernel

end CFSG.KC.Misc.Oq

namespace CFSG.KC.Misc.Oq

public theorem bEntK_letN (y : ℕ) (k : ℕ → ℕ) : bEntK.letN y k = k y := by cases y <;> rfl

end CFSG.KC.Misc.Oq

namespace CFSG.KC.Misc.Oq

public theorem eEqN_iff {a b : ℕ} : eqN a b = true ↔ a = b := by
  change Nat.beq a b = true ↔ _
  exact ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

end CFSG.KC.Misc.Oq

namespace CFSG.KC.Misc.Oq
open CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOne
open CFSG.KC.Misc

public theorem unpack6_om2K : unpack6 om2K = compT omT omT := by decide +kernel

end CFSG.KC.Misc.Oq

namespace CFSG.KC.Misc.Oq
open CFSG.LocalAnalysis.ComponentInitial.ChevSp6EpsOne
open CFSG.KC.Misc

public theorem unpack6_idK : unpack6 idK = idT := by decide +kernel

end CFSG.KC.Misc.Oq
