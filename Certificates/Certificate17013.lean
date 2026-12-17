module

public import CFSG.Quasithin.EmptyFaithful.S143PAInputs
import CFSG.Adapters.ProjectiveSpecialLinear
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.Perm.Sign
import CFSG.Mathlib.GroupTheory.Perm.Sign.EvenInvolSwap

public section

open CFSG CFSG.Quasithin CFSG.Quasithin.S143 CFSG.Quasithin.S143.A6Model

namespace CertificateChecks.Batch17013

open CFSG CFSG.Quasithin CFSG.Quasithin.S143 CFSG.Quasithin.S143.A6Model

set_option maxRecDepth 100000 in
public theorem n6Comm_not_transvection_0 :  ∀ σ : Equiv.Perm (Fin 6), σ.sign = 1 → σ ≠ 1 →
    ∃ b₁ b₂ : N6, n6Comm σ b₁ ≠ 1 ∧ n6Comm σ b₂ ≠ 1 ∧ n6Comm σ b₁ ≠ n6Comm σ b₂  := by
  decide +kernel

end CertificateChecks.Batch17013

namespace Certificates

open CertificateChecks

open CFSG CFSG.Quasithin CFSG.Quasithin.S143 CFSG.Quasithin.S143.A6Model in
theorem certificate17013 : (
 ∀ σ : Equiv.Perm (Fin 6), σ.sign = 1 → σ ≠ 1 →
    ∃ b₁ b₂ : N6, n6Comm σ b₁ ≠ 1 ∧ n6Comm σ b₂ ≠ 1 ∧ n6Comm σ b₁ ≠ n6Comm σ b₂ 
)
    ∧ (
 ∀ (p q : Fin 6) (σ : Equiv.Perm (Fin 6)), p ≠ q →
    σ * Equiv.swap p q = Equiv.swap p q * σ → (σ p = p ∧ σ q = q) ∨ (σ p = q ∧ σ q = p) 
)
    ∧ (
 ∀ (p q : Fin 6) (σ : Equiv.Perm (Fin 6)), p ≠ q → σ.sign = 1 →
    σ * σ = 1 → σ p = q → ∃ a b : Fin 6, a ≠ b ∧ Equiv.swap p q * σ = Equiv.swap a b 
)
    ∧ (
 ∀ p q a b : Fin 6, p ≠ q → a ≠ b →
    ∃ τ : Equiv.Perm (Fin 6), τ.sign = 1 ∧ τ * Equiv.swap p q * τ⁻¹ = Equiv.swap a b 
) := by
  exact ⟨@CertificateChecks.Batch17013.n6Comm_not_transvection_0, @CFSG.swap_comm_cases', @CFSG.even_invol_swap, @CFSG.exists_even_conj_swap⟩

end Certificates
