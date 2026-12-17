module

public import CFSG.Foundations.Basic
public import Mathlib.Order.CompletePartialOrder
import CFSG.GroupTheory.Fitting.LayerTopBot

namespace CFSG.ComponentClassification.HarrisLit
open CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem map_center_layer_le_pCore [Finite G] (hO : pPrimeCore 2 G = ⊥) :
    (center ↥(layer G)).map (layer G).subtype ≤ pCore 2 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact CFSG.WholeGroup.center_layer_le_pCore_of_pPrimeCore_eq_bot 2 hO

end CFSG.ComponentClassification.HarrisLit

namespace CFSG.Quasithin.H13.Ch4.G443J4.Lay
variable {Y : Type} [Group Y] [Finite Y]

public theorem layer_eq_sup_others {S : Subgroup Y} (hS : CFSG.IsComponent S) :
    sSup {T : Subgroup Y | CFSG.IsComponent T ∧ T ≠ S} ≤ Subgroup.centralizer (S : Set Y) ∧
      CFSG.layer Y = S ⊔ sSup {T : Subgroup Y | CFSG.IsComponent T ∧ T ≠ S} :=
  CFSG.WholeGroup.layer_eq_sup_others hS

end CFSG.Quasithin.H13.Ch4.G443J4.Lay

namespace CFSG.Quasithin.H13.Ch4.G443J4.Lay
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem center_layer_eq_bot (hY : CFSG.solvableRadical Y = ⊥) :
    (Subgroup.center (CFSG.layer Y)).map (CFSG.layer Y).subtype = ⊥ :=
  CFSG.WholeGroup.center_layer_eq_bot_of_solvableRadical_eq_bot hY

end CFSG.Quasithin.H13.Ch4.G443J4.Lay

namespace CFSG.ComponentClassification.HarrisLit
open CFSG
open Subgroup
open scoped commutatorElement

public theorem pCore_le_centralizer_layer {G : Type*} [Group G] [Finite G] :
    pCore 2 G ≤ centralizer (layer G : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact CFSG.WholeGroup.pCore_le_centralizer_layer 2

end CFSG.ComponentClassification.HarrisLit
