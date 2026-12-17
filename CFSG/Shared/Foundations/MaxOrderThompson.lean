module

public import CFSG.Foundations.MaxCardThompson
public import Mathlib.GroupTheory.PGroup
import CFSG.Foundations.MaxOrderThompson
import Lean.Elab.Tactic.Omega.MinNatAbs

namespace CFSG.GH72.G5a
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem ambientMaxCardZJ_ne_bot [Finite G] {p : ℕ} (hp : p.Prime) {P : Subgroup G}
    (hP : IsPGroup p P) (hP1 : P ≠ ⊥) : ambientMaxCardZJ P ≠ ⊥ := by
  have : Nontrivial P := (nontrivial_iff_ne_bot P).mpr hP1
  rw [ambientMaxCardZJ_eq_map, maxCardZJ_eq_orderZJ, Ne,
    map_eq_bot_iff_of_injective _ P.subtype_injective]
  exact orderZJ_ne_bot_of_isPGroup hp hP

end CFSG.GH72.G5a
