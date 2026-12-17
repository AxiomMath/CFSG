module

public import CFSG.ClassicalInvolution.SmallCases.Hat2A7FactsInputs
import Certificates.Kernel.Hat2A7.Facts

namespace Certificates.Kernel.Hat2A7
open CFSG.ClassicalInvolution.Hat2A7
open Equiv
open Equiv.Perm

public theorem sq_eq_one_of_commute_gens :
    ∀ σ : Perm (Fin 7), σ * (sD : Perm (Fin 7)) = (sD : Perm (Fin 7)) * σ →
      σ * (tD : Perm (Fin 7)) = (tD : Perm (Fin 7)) * σ → σ * σ = 1 := by
  intro σ hs ht
  have hs' : ∀ x, σ ((sD : Perm (Fin 7)) x) = (sD : Perm (Fin 7)) (σ x) := fun x => by
    simpa only [Perm.mul_apply] using congrArg (fun p : Perm (Fin 7) => p x) hs
  have ht' : ∀ x, σ ((tD : Perm (Fin 7)) x) = (tD : Perm (Fin 7)) (σ x) := fun x => by
    simpa only [Perm.mul_apply] using congrArg (fun p : Perm (Fin 7) => p x) ht
  have h6 : σ 6 = 6 := common_fixed _ (by rw [← ht']; rfl) (by rw [← hs']; rfl)
  have h1 : σ 1 = (tD : Perm (Fin 7)) (σ 0) := ht' 0
  have h3 : σ 3 = (sD : Perm (Fin 7)) (σ 1) := hs' 1
  have h2 : σ 2 = (tD : Perm (Fin 7)) (σ 3) := ht' 3
  have h5 : σ 5 = (sD : Perm (Fin 7)) (σ 4) := hs' 4
  have hf : ∀ x, σ x = commTable (σ 0) (σ 4) x := by
    intro x
    fin_cases x
    · rfl
    · exact h1
    · change σ 2 = commTable (σ 0) (σ 4) 2
      rw [h2, h3, h1]
      rfl
    · change σ 3 = commTable (σ 0) (σ 4) 3
      rw [h3, h1]
      rfl
    · rfl
    · exact h5
    · exact h6
  have key := commTable_invol (σ 0) (σ 4)
    (fun x => (hf _).symm.trans ((ht' x).trans (congrArg _ (hf x))))
    (fun x => (hf _).symm.trans ((hs' x).trans (congrArg _ (hf x))))
    (fun x y h => σ.injective ((hf x).trans (h.trans (hf y).symm)))
  refine Equiv.Perm.ext fun x => ?_
  rw [Perm.mul_apply, Perm.one_apply, hf (σ x), hf x]
  exact key x

end Certificates.Kernel.Hat2A7
