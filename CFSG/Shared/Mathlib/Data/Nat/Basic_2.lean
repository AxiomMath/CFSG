module

public import Certificates.Data.CFSGNative.Th.Orbit
import Mathlib.Data.Nat.Basic

namespace CFSG.KS.SporSch.LySyl

public theorem allIn_of {lo hi : Nat} {p : Nat → Bool} (h : ∀ i, lo ≤ i → i < hi → p i = true) :
    CFSG.Sporadic.Th.Native.allIn lo hi p = true := by
  unfold CFSG.Sporadic.Th.Native.allIn
  have key : ∀ m, m ≤ hi - lo → Nat.all m (fun k _ => p (lo + k)) = true := by
    intro m
    induction m with
    | zero => intro; simp
    | succ m ih =>
      intro hm
      rw [Nat.all_succ, Bool.and_eq_true]
      exact ⟨ih (by omega), h _ (by omega) (by omega)⟩
  exact key _ le_rfl

end CFSG.KS.SporSch.LySyl
