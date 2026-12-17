module

public import CFSG.LocalAnalysis.AGLEmbedding.J3MSideDefs
import CFSG.Assembly.OddCoreElimination.CentralizerContainmentKernel

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem relIndex_blockCentralizer_eq {M L Y : Subgroup G} (hYM : Y ≤ M) :
    (Y ⊓ blockCentralizer M L).relIndex Y =
      (barM M Y ⊓ Subgroup.centralizer (barM M L : Set (↥M ⧸ CFSG.pCore 2 ↥M))).relIndex
        (barM M Y) := by
  rw [Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_left,
    ← Subgroup.relIndex_subgroupOf hYM]
  have h : (blockCentralizer M L).subgroupOf M =
      (Subgroup.centralizer (barM M L : Set (↥M ⧸ CFSG.pCore 2 ↥M))).comap
        (QuotientGroup.mk' (CFSG.pCore 2 ↥M)) :=
    Subgroup.comap_map_eq_self_of_injective M.subtype_injective _
  rw [h, Subgroup.relIndex_comap]
  rfl

end CFSG.AGLEmbedding
