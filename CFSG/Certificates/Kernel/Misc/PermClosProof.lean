module

public import CFSG.Certificates.Kernel.Misc.PermClosSound
import CFSG.Certificates.Kernel.LocalQTPermSound
import Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.KC.Misc.Clos

open Equiv CFSG.KC.LQT

theorem sortAt_spec {N : ℕ} {E SG : ℕ → ℕ} {i : ℕ} (h : sortAt N E SG i = true) :
    SG i < N ∧ (i + 1 < N → E (SG i) < E (SG (i + 1))) := by
  obtain ⟨a, b⟩ := KS.Mat3.andB_true3 h
  exact ⟨Nat.blt_eq.mp a, fun hi => Nat.blt_eq.mp (PH.impB_true b (Nat.blt_eq.mpr hi))⟩

end CFSG.KC.Misc.Clos

end
