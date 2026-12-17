module

public import CFSG.LieType.ChevTwo.OppCl.Defs
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Cyclic_3

public section

namespace CFSG.LieType.ChevTwo.OppCl.TK

open CFSG.Open CFSG.LieType.BorelTits

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V] {H : Type} [Group H]

theorem eq_of_forall_apply_perm {ρ : H →* Module.End F V} (hρ : Function.Injective ρ)
    (r : Equiv.Perm V) {a b : H} (h : ∀ v, ρ a (r v) = ρ b (r v)) : a = b := by
  refine hρ (LinearMap.ext fun w => ?_)
  have := h (r⁻¹ w)
  rwa [sylApplyInv] at this

theorem semilin_map_add {r : Equiv.Perm V} (hr : r ∈ semilinGroup F V) (u v : V) :
    r (u + v) = r u + r v := hr.1 u v

theorem semilin_map_zero {r : Equiv.Perm V} (hr : r ∈ semilinGroup F V) : r 0 = 0 := by
  have h := hr.1 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

end CFSG.LieType.ChevTwo.OppCl.TK
