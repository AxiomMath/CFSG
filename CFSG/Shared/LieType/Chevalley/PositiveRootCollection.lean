module

public import CFSG.LieType.Chevalley.ParabolicRootFactorData
import CFSG.LieType.Chevalley.PositiveRootCollection

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem add_mem_parabolicPosRoots {J : Set (Fin τ.rank)} {α β : Fin τ.rank → ℤ}
    (hα : α ∈ parabolicPosRoots τ J) (hβ : β ∈ parabolicPosRoots τ J) {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hr : IsRoot τ (a • α + b • β)) :
    a • α + b • β ∈ parabolicPosRoots τ J := by
  refine ⟨⟨hr, fun i hi => ?_⟩, hr, ?_⟩
  · simp [hα.1.2 i hi, hβ.1.2 i hi]
  · rw [height_nsmul_add_nsmul]
    have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have hb' : (1 : ℤ) ≤ b := by exact_mod_cast hb
    nlinarith [hα.2.2, hβ.2.2]

end CFSG.LieType.Chevalley
