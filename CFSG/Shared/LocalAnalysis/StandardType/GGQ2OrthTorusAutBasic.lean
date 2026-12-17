module

public import CFSG.LocalAnalysis.StandardType.GGQ2OrthBlocksDefs
import CFSG.LocalAnalysis.StandardType.GGQ2OrthTorusAutBasic
import CFSG.LocalAnalysis.StandardType.GGQ2SpBlocksCentExt

namespace CFSG.StandardType.GGQ2Frame.OrthBlocks
open Matrix
open CFSG.Open (StatedSp)
variable {K : Type} [Field K] (ζ : Multiplicative (ZMod 3) →* SpecialLinearGroup (Fin 2) K) (t : ℕ) (δ : Fin 2)

public theorem otau_zero : otau ζ t δ 0 = 1 := by
  rw [otau, map_zero, SpBlocks.tau_zero, Subgroup.coe_one]

end CFSG.StandardType.GGQ2Frame.OrthBlocks

namespace CFSG.StandardType.GGQ2Frame.OrthBlocks
open Matrix
open CFSG.Open (StatedSp)
variable {K : Type} [Field K] (ζ : Multiplicative (ZMod 3) →* SpecialLinearGroup (Fin 2) K) (t : ℕ) (δ : Fin 2)

public theorem otau_add (u v : PlaneRaw.V t) : otau ζ t δ (u + v) = otau ζ t δ u * otau ζ t δ v := by
  rw [otau, otau, otau, map_add, SpBlocks.tau_add, Subgroup.coe_mul]

end CFSG.StandardType.GGQ2Frame.OrthBlocks
