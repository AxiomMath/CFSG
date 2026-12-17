module

public import CFSG.LocalAnalysis.OddStandard.AltStdSmall4Defs

namespace CFSG.OddStandard.AltStdSmall4
open Subgroup
open Equiv
open AltStdBal
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {L : Subgroup G} {Q : Subgroup G} {n : ℕ} {θ : L ≃* alternatingGroup (Fin n)} {z : G}

public theorem z_mul_self (c : Config G L Q n θ z) : z * z = 1 := by
  rw [← sq, ← c.ot.cyc.order, pow_orderOf_eq_one]

end CFSG.OddStandard.AltStdSmall4
