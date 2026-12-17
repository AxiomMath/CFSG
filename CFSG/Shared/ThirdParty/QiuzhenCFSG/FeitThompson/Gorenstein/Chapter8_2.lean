module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Gorenstein.Chapter8_2

namespace CFSG.ABGLocalTools
open Subgroup
open scoped Pointwise
variable {p : ℕ} {G : Type*} [Group G] [Finite G] [Fact p.Prime]

omit [Finite G] [Fact p.Prime] in
public theorem thompsonCenter_le_self (P : Subgroup G) : thompsonCenter (G := G) P ≤ P :=
  inf_le_left.trans (sSup_le fun _ hA => hA.1)

end CFSG.ABGLocalTools
