module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LieType.BorelTits.Kempf
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilyGL3Tools
public import CFSG.Sporadic.Schreier.J4SSylowBase
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits
open scoped Pointwise commutatorElement

namespace SBc17

theorem not_seventeen_dvd_card_sl {d : ℕ} (hd : d = 4 ∨ d = 5) :
    ¬ 17 ∣ Nat.card (Matrix.SpecialLinearGroup (Fin d) (ZMod 2)) := by
  rcases hd with rfl | rfl
  · rw [card_SL_four_two]
    decide
  · rw [card_sl_five_zmod_two]
    decide

end SBc17

end CFSG.Quasithin
