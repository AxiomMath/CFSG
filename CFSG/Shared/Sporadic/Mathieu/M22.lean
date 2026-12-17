module

public import CFSG.Blueprint.NativeSporadic
import CFSG.Foundations.KCore
import CFSG.Sporadic.Mathieu.M22

namespace CFSG.EvenSporadicStandard.M22Std
open Subgroup
open CFSG.Blueprint
open CFSG.Blueprint.NativeSporadic
open scoped Pointwise

public theorem center_eq_bot_of_isSporadic
    {Y : Type} [Group Y] (hY : IsSporadic Y .M22) : center Y = ⊥ := by
  obtain ⟨e₀⟩ := hY
  have e : Y ≃* NativeSporadic.M22 := e₀
  exact center_eq_bot_congr e.symm Quasithin.H13.J4.center_M22

end CFSG.EvenSporadicStandard.M22Std
