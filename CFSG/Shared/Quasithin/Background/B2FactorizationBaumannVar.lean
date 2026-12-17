module

public import Mathlib.GroupTheory.Sylow
import CFSG.GroupTheory.PCore.Construction

namespace CFSG.Quasithin.SimsE2.E214F
open CFSG.Quasithin
variable {Y : Type} [Group Y] [Finite Y]

public theorem mem_sylow_of_mem_normalizer (Q : Sylow 2 Y) {x : Y}
    (hxN : x ∈ Subgroup.normalizer ((Q : Subgroup Y) : Set Y)) {n : ℕ} (hxn : x ^ 2 ^ n = 1) :
    x ∈ (Q : Subgroup Y) := by
  have hR : IsPGroup 2 ↥(Subgroup.zpowers x ⊔ (Q : Subgroup Y)) := IsPGroup.to_sup_of_normal_right'
    (B2F.isPGroup_zpowers hxn) Q.isPGroup (Subgroup.zpowers_le.mpr hxN)
  exact Q.maximal_isPGroup.le_of_ge hR le_sup_right
    (Subgroup.mem_sup_left (Subgroup.mem_zpowers x))

end CFSG.Quasithin.SimsE2.E214F
