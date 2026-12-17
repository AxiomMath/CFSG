module

public import CFSG.LocalAnalysis.QuasithinUnique.FusionDatum

namespace CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {M : Subgroup G} {U : Subgroup G} {z : G}

public theorem UniqueFusionDatum.le_centralizer (hd : UniqueFusionDatum T M U z) {u : G}
    (hu : u ∈ U) : U ≤ Subgroup.centralizer ({u} : Set G) := by
  intro a ha
  rw [Subgroup.mem_centralizer_singleton_iff]
  have := hd.elem.1
  exact congrArg Subtype.val (this.is_comm.comm (⟨a, ha⟩ : U) ⟨u, hu⟩)

end CFSG.QuasithinUnique
