module

public import CFSG.Blueprint.NativeSporadic

public section

namespace CFSG.Monster.GMS

open CFSG.Blueprint.NativeSporadic

@[expose] noncomputable def co1Act : Representation (ZMod 2) Co1 (Fin 24 → ZMod 2) where
  toFun g := Matrix.mulVecLin (g : Matrix (Fin 24) (Fin 24) (ZMod 2))
  map_one' := by
    simp only [Units.val_one, Submonoid.coe_one, Matrix.mulVecLin_one]
    rfl
  map_mul' g h := by
    simp only [Units.val_mul, Submonoid.coe_mul, Matrix.mulVecLin_mul]
    rfl

@[expose] def Co1ModuleUniqueness : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V], Module.finrank (ZMod 2) V = 24 →
    ∀ ρ : Representation (ZMod 2) Co1 V, ρ ≠ 1 →
      ∃ ψ : V ≃ₗ[ZMod 2] (Fin 24 → ZMod 2), ∀ g v, ψ (ρ g v) = co1Act g (ψ v)

end CFSG.Monster.GMS

end

namespace CFSG.Monster.GMS.S365
open CFSG.Blueprint.NativeSporadic

public theorem eq_one_of_forall_act (A : Co1) (h : ∀ v, co1Act A v = v) : A = 1 := by
  refine Units.ext (Subtype.ext ?_)
  rw [Matrix.ext_iff_mulVec]
  intro v
  simp only [Units.val_one, Submonoid.coe_one, Matrix.one_mulVec]
  exact h v

end CFSG.Monster.GMS.S365

namespace CFSG.Monster.GMS.EdgeSq
open CFSG.Blueprint.NativeSporadic
open scoped Matrix

public theorem co1Act_mul_apply (g h : Co1) (v : Fin 24 → ZMod 2) :
    co1Act (g * h) v = co1Act g (co1Act h v) := by
  rw [map_mul]
  rfl

end CFSG.Monster.GMS.EdgeSq

namespace CFSG.Monster.Tri
open CFSG.Monster.GMS
open CFSG.Blueprint.NativeSporadic

public theorem co1Act_inv_co1Act (g : Co1) (v : Fin 24 → ZMod 2) : co1Act g⁻¹ (co1Act g v) = v := by
  calc co1Act g⁻¹ (co1Act g v) = (co1Act g⁻¹ * co1Act g) v := (mul_apply_eq_comp _ _ _).symm
    _ = co1Act (g⁻¹ * g) v := by rw [map_mul]
    _ = v := by rw [inv_mul_cancel, map_one, one_apply_eq_self]

end CFSG.Monster.Tri
