module

public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Defs

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup

variable {G : Type} [Group G]

theorem natCard_range_quaternion {Y : Type} [Group Y] {f : QuaternionGroup 2 →* Y}
    (hf : Function.Injective f) : Nat.card f.range = 8 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, Nat.card_eq_fintype_card]
  decide

end CFSG.OddStandard.SmallF3.Omega
