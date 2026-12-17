module

public import CFSG.Quasithin.Background.A4Defs
public import CFSG.Quasithin.Background.B6Defs
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.Quasithin.H13

public theorem twoResidual_eq_oTwoUpper_bridge {D : Type*} [Group D] [Finite D]
    (X : Subgroup D) : twoResidual X = oTwoUpper X := by
  unfold twoResidual
  exact le_antisymm (iInf₂_le _ ⟨oTwoUpper_le X, le_normalizer_oTwoUpper X,
    fun _ hx => exists_pow_mem_oTwoUpper X hx⟩)
    (le_iInf₂ fun _ hN => oTwoUpper_le_of_pow_mem hN.2.2)

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.C58
open CFSG.Quasithin
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.SBd2.oTwoUpper_le_of_le_sup_two {X A B : Subgroup G} (hXAB : X ≤ A ⊔ B) (hB : IsPGroup 2 B)
    (hBA : B ≤ normalizer (A : Set G)) : oTwoUpper X ≤ A :=
  oTwoUpper_le_of_pow_mem fun _ hx => exists_pow_mem hB hBA (hXAB hx)

end CFSG.Quasithin.C58
