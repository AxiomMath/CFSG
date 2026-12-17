module

public import CFSG.HardMathSupport.Kantor79.CommutatorSpace
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.StandardType.ZS.LemmaOneSixSetting
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

open Module in
open CFSG.HardMathSupport.Kantor79 in
public theorem zsr8C_apply_eq_neg_of_mem_movedSpace {x : U ≃ₗ[ZMod p] U} (hx : x * x = 1)
    {v : U} (hv : v ∈ movedSpace x) : x v = -v := by
  obtain ⟨w, rfl⟩ := hv
  change x (x w - w) = -(x w - w)
  rw [map_sub]
  have hxx : x (x w) = w := by
    have h := congrArg (fun e : U ≃ₗ[ZMod p] U => e w) hx
    simpa [mul_apply_eq_comp] using h
  rw [hxx]
  abel

end CFSG.StandardType.ZS.LemmaOneSixSetting
