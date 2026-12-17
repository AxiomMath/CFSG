module

public import CFSG.LocalAnalysis.StandardType.GGQ2LinBlocksDefs
import CFSG.LocalAnalysis.StandardType.GGQ2LinBlocksBasic
import CFSG.LocalAnalysis.StandardType.GGQ2LinTorusAutBasic
import CFSG.LocalAnalysis.StandardType.GGQ2SpBlocksCentExt

namespace CFSG.StandardType.GGQ2Frame.LinBlocks
open Matrix
open CFSG.Open (StatedSp)
variable {K : Type} [Field K] (ζ : Multiplicative (ZMod 3) →* SpecialLinearGroup (Fin 2) K) (t : ℕ) (ε : Fin 2)

public theorem tau_injective_lin (hζ : Function.Injective ζ) :
    Function.Injective (tau ζ t ε) := by
  intro u v h
  have h' : (SpBlocks.tau ζ t u : ↥(StatedSp t K)) = SpBlocks.tau ζ t v := by
    apply Subtype.ext
    apply planeExt_injective t ε
    rw [← tau_eq_planeExt, ← tau_eq_planeExt]
    exact h
  exact SpBlocks.tau_injective hζ t h'

end CFSG.StandardType.GGQ2Frame.LinBlocks
