module

public import Certificates.Certificate17013
public import CFSG.Adapters.ProjectiveSpecialLinear


public section

namespace CFSG.Quasithin.S143

namespace A6Model

theorem perm_eq_of_n6Act_eq {σ σ' : Equiv.Perm (Fin 6)} (h : ∀ b : N6, n6Act σ b = n6Act σ' b) :
    σ = σ' := by
  have h1 : σ'⁻¹ * σ = 1 := by
    apply n6_faithful_perm
    intro b
    rw [map_mul, MulAut.mul_apply, h b, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  exact (inv_mul_eq_one.mp h1).symm

end A6Model

end CFSG.Quasithin.S143
