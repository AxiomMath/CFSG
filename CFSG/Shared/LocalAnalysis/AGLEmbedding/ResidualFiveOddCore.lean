module

public import CFSG.Assembly.OddCoreElimination.CentralizerContainmentKernel
public import CFSG.LocalAnalysis.AGLEmbedding.WeakBlockDefs

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_barM_of_mem_barM_normalizer {M S : Subgroup G}
    {x : ↥M ⧸ CFSG.pCore 2 ↥M} (hx : x ∈ barM M (Subgroup.normalizer (S : Set G))) :
    x ∈ Subgroup.normalizer (barM M S : Set (↥M ⧸ CFSG.pCore 2 ↥M)) := by
  obtain ⟨m, hm, rfl⟩ := hx
  exact LocalAnalysis.RankThreeTheoremC.TenThreeThree.mem_normalizer_barM m.2 (Subgroup.mem_subgroupOf.mp hm)

end CFSG.AGLEmbedding
