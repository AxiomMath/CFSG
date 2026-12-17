module

public import CFSG.Foundations.Basic
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

namespace CFSG.Sporadic.ONOddCore
open CFSG.LocalCores

public theorem component_card_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {B : Subgroup G} (hB : IsComponent B) :
    IsComponent (B.map e.toMonoidHom) ∧ Nat.card (B ⧸ Subgroup.center B) =
      Nat.card (B.map e.toMonoidHom ⧸ Subgroup.center (B.map e.toMonoidHom)) :=
  ⟨isComponent_map_mulEquiv e hB,
    card_quotient_center_congr (B.equivMapOfInjective e.toMonoidHom e.injective)⟩

end CFSG.Sporadic.ONOddCore
