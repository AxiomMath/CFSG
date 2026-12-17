module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.DFinsupp

namespace CFSG.EvenSporadicStandard.HNRecog.Swap
open Module
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

omit [Finite V] in
public lemma pow_apply_eq_self (z : V ≃ₗ[ZMod 2] V) {w : V} (hw : z w = w) (s : ℕ) :
    (z ^ s) w = w := by
  induction s with
  | zero => rfl
  | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, hw]

end CFSG.EvenSporadicStandard.HNRecog.Swap

namespace CFSG
open Module
universe u v
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

public theorem coe_pow_eq (x : V ≃ₗ[K] V) (n : ℕ) :
    ((x ^ n : V ≃ₗ[K] V) : V →ₗ[K] V) = (x : V →ₗ[K] V) ^ n := by
  ext v
  simp [pow_apply_eq_iterate]

end CFSG

namespace CFSG.Quasithin.SzN31.CntLin
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

public theorem apply_inv_apply (x : V ≃ₗ[ZMod 2] V) (v : V) : x (x⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, mul_inv_cancel]
  rfl

end CFSG.Quasithin.SzN31.CntLin
