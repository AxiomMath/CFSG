module

public import CFSG.Sporadic.Ly.Setup

@[expose] public section

namespace CFSG.Sporadic.Ly

open CFSG.Sporadic.LySchreier MulAction

variable (hseed : LySeed)

theorem a_mul_self : a hseed * a hseed = 1 := by
  apply mat_injective hseed
  rw [mat_mul, mat_a, mat_one]
  exact mA_sq hseed

theorem a_inv : (a hseed)⁻¹ = a hseed := by
  rw [inv_eq_iff_mul_eq_one]
  exact a_mul_self hseed

noncomputable def genG (z : ℤ) : J hseed :=
  if z = 1 then a hseed else if z = -1 then (a hseed)⁻¹ else if z = 2 then b hseed else (b hseed)⁻¹

noncomputable abbrev root : Fin 8835156 := ⟨0, by norm_num⟩

end CFSG.Sporadic.Ly
