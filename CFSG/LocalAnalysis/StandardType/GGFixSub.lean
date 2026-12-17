module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.StandardType

@[expose] def ggFixSub {X : Type*} [Group X] (e : MulAut X) : Subgroup X where
  carrier := {l | e l = l}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, ha, hb]
  one_mem' := map_one e
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_inv, ha]

@[simp] theorem mem_ggFixSub {X : Type*} [Group X] {e : MulAut X} {l : X} :
    l ∈ ggFixSub e ↔ e l = l :=
  Iff.rfl

end CFSG.StandardType

end

namespace CFSG.StandardType.SCFourCover
variable {C : Type} {R : Type} [Group C] [Group R] (ε : C ≃* R)

public theorem congr_symm_apply_symm (b : MulAut R) (m : R) :
    (MulAut.congr ε).symm b (ε.symm m) = ε.symm (b m) := by
  rw [MulAut.congr_symm_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
    MulEquiv.apply_symm_apply]

end CFSG.StandardType.SCFourCover
