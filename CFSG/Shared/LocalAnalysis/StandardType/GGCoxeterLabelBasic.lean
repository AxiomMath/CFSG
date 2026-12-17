module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Reflection
import CFSG.LocalAnalysis.StandardType.GGCoxeterLabelBasic

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

public theorem orderOf_reflection_mul_dvd_of_four (hp : p ≠ 2) {a b : U}
    {φ ψ : Module.Dual (ZMod p) U} (hφ : φ a = 2) (hψ : ψ b = 2) (h4 : φ b * ψ a = 4) :
    orderOf (Module.reflection hφ * Module.reflection hψ) ∣ p := by
  rw [orderOf_dvd_iff_pow_eq_one]
  exact CFSG.StandardType.reflection_mul_reflection_pow_char hφ hψ
    ((Fact.out : p.Prime).odd_of_ne_two hp) h4

end CFSG.StandardType.ZS

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime] {U : Type} [AddCommGroup U] [Module (ZMod p) U]

public theorem reflection_mul_comm_of_apply_eq_zero {u v : U} {φ ψ : Module.Dual (ZMod p) U}
    (hu : φ u = 2) (hv : ψ v = 2) (h1 : φ v = 0) (h2 : ψ u = 0) :
    Module.reflection hu * Module.reflection hv = Module.reflection hv * Module.reflection hu := by
  have h := reflection_mul_reflection_pow_two hu hv h1 h2
  rw [pow_two] at h
  calc Module.reflection hu * Module.reflection hv
      = (Module.reflection hu * Module.reflection hv)⁻¹ := (inv_eq_of_mul_eq_one_right h).symm
    _ = Module.reflection hv * Module.reflection hu := by
        rw [mul_inv_rev, Module.reflection_inv, Module.reflection_inv]

end CFSG.StandardType.ZS
