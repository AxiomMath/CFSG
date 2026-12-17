module

public import Certificates.Data.RouteP.Q0Planes
import Lean.Elab.Tactic.Omega.MinNatAbs
import Mathlib.Tactic.ReduceModChar

namespace CertificateChecks.KernelRouteP
open CFSG.EvenSporadicStandard.TwoFi22.DS81.RouteP.Model.Native
open CFSG.Sporadic.Th.Native

public theorem anyIn_iff {lo hi : Nat} {p : Nat → Bool} :
    anyIn lo hi p = true ↔ ∃ i, lo ≤ i ∧ i < hi ∧ p i = true := by
  unfold anyIn
  rw [Bool.not_eq_true', Bool.eq_false_iff, Ne, CFSG.KS.PK.mth_allIn_iff]
  constructor
  · intro h
    by_contra hc
    exact h fun i h1 h2 => by simpa using fun hp => hc ⟨i, h1, h2, hp⟩
  · rintro ⟨i, h1, h2, hp⟩ h
    have := h i h1 h2
    simp [hp] at this

end CertificateChecks.KernelRouteP
