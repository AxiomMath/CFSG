module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Init.Core
public import Init.Data.Zero
public import Mathlib.Algebra.Module.Defs

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Quotient.Card`

Lemmas about notions from `Mathlib.LinearAlgebra.Quotient.Card` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_stab {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) (p : X) :
    Nat.card (MulAction.stabilizer H p) = Nat.card (H ⊓ MulAction.stabilizer G p : Subgroup G) :=
  Nat.card_congr
    { toFun := fun g => ⟨g.1.1, g.1.2, g.2⟩
      invFun := fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

section

theorem latw_single_smul_sum {p : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {N : Type} [Fintype N] [DecidableEq N] (k : N) (v : N → V) :
    ∑ i, ((Pi.single k (1 : ZMod p) : N → ZMod p) i) • v i = v k := by
  refine (Fintype.sum_eq_single k ?_).trans ?_
  · intro i hi
    rw [Pi.single_apply, ite_eq_right hi, zero_smul]
  · rw [Pi.single_apply, ite_eq_left rfl, one_smul]

end

end CFSG
