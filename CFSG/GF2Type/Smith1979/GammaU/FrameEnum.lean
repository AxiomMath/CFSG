module

public import CFSG.GF2Type.Smith1979.GammaU.StepABase

public section

namespace CFSG.GF2Type.Smith1979.GammaU.StepA

open CFSG.GF2Type.Smith1979.GammaU Module

@[expose] def Canon (r : Array ℕ) : Prop := r.size = 12 ∧ ∀ x ∈ r, x < 4096

theorem inv_rows {g gi : Array ℕ} (hg : gammaUN g = true) (hmul : mulR g gi = idR) (y : V12) :
    (toU g hg)⁻¹ y = linOfRows gi y := by
  apply (toU g hg).injective
  rw [apply_inv_apply, toU_apply, ← linOfRows_mulR, hmul, linOfRows_idR]

end CFSG.GF2Type.Smith1979.GammaU.StepA
