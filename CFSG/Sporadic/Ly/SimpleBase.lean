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

noncomputable def genG (z : ℤ) : J hseed :=
  if z = 1 then a hseed else if z = -1 then (a hseed)⁻¹ else if z = 2 then b hseed else (b hseed)⁻¹

noncomputable abbrev root : Fin 8835156 := ⟨0, by norm_num⟩

end CFSG.Sporadic.Ly
