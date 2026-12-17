module

public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicBaseNative
public import Certificates.Data.Kernel.LocalQT.Base

namespace CFSG.KC.LQT.PP
open CFSG.KC.Ord
open CFSG.KC.LQT.BC
open CFSG.QuasithinUnique.K1.SporadicPerm

public theorem slpOKK_spec (prog : List (Nat × Nat)) (m : Nat) (h : slpOKK prog m = true) :
    slpValidAux prog m = true := by
  induction prog generalizing m with
  | nil => simp [slpValidAux]
  | cons p rest ih =>
    have h' : CFSG.KC.Ord.andB (CFSG.KC.Ord.andB (Nat.blt p.1 m) (Nat.blt p.2 m)) (slpOKK rest (Nat.succ m)) = true := h
    have e : ∀ a b : Bool, CFSG.KC.Ord.andB a b = (a && b) := by intro a b; cases a <;> cases b <;> rfl
    simp only [e, Bool.and_eq_true, Nat.blt_eq] at h'
    simp only [slpValidAux, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h'.1.1, h'.1.2⟩, ih (m + 1) h'.2⟩

end CFSG.KC.LQT.PP
