module

public import CFSG.FeitThompson.OddOrderTheorem
public import CFSG.LocalAnalysis.OddStandard.HigherRank.YamadaG23.Lit.LitDefs
public import CFSG.LocalAnalysis.OddStandard.HigherRank.YamadaG23.Lit.LitBasic
import CFSG.Shared.FeitThompson.OddOrderTheorem_10

public section

namespace CFSG.OddStandard.HigherRank.YamadaG23

open Subgroup

theorem lit_solvable_sup {X : Type*} [Group X] {T P : Subgroup X} [P.Normal]
    (hT : Group.IsSolvable ↥T) (hP : Group.IsSolvable ↥P) : Group.IsSolvable ↥(T ⊔ P) := by
  have := hT
  have := hP
  rw [sup_comm]
  exact isSolvable_sup_of_normal_solvable P T

theorem lit_solvable_litP {X : Type*} [Group X] [Finite X] {Z : Subgroup X}
    (hZ : ∀ z ∈ Z, ∀ x : X, z * x = x * z) : Group.IsSolvable ↥(litP Z) := by
  have hZsolv : Group.IsSolvable ↥Z :=
    Group.isSolvable_of_comm fun a b => Subtype.ext (hZ a a.2 (b : X))
  have hOsolv : Group.IsSolvable ↥(CFSG.oddCore X) := Quasithin.A312.oddCore_isSolvable X
  change Group.IsSolvable ↥(Z ⊔ CFSG.oddCore X)
  exact lit_solvable_sup (T := Z) (P := CFSG.oddCore X) hZsolv hOsolv

end CFSG.OddStandard.HigherRank.YamadaG23
