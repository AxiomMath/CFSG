module

public import CFSG.Open.GLADefs
import CFSG.GroupTheory.LocalCores.PrimeSetCore

namespace CFSG.LocalAnalysis.ComponentInitial.ProjectivePlane
open CFSG.Open

public theorem coprime_card_GLAPPrimeCore {p : ℕ} (hp : p.Prime) (X : Type*) [Group X] [Finite X] :
    Nat.Coprime p (Nat.card (GLAPPrimeCore p X)) := by
  set π : Set Nat.Primes := {q | q.val ≠ p}
  have hiff : ∀ N : Subgroup X, Nat.Coprime p (Nat.card N) ↔ CFSG.IsPiSubgroup π N := by
    intro N
    rw [hp.coprime_iff_not_dvd]
    constructor
    · intro hN q hq hqp
      exact hN (hqp ▸ hq)
    · intro hN hdvd
      exact hN ⟨p, hp⟩ hdvd rfl
  have heq : GLAPPrimeCore p X = CFSG.piCore π X := by
    unfold GLAPPrimeCore CFSG.pPrimeCore CFSG.piCore
    congr 1
    ext N
    exact and_congr_right fun _ => hiff N
  rw [hiff, heq]
  exact CFSG.LocalCores.piCore_isPiSubgroup π

end CFSG.LocalAnalysis.ComponentInitial.ProjectivePlane
