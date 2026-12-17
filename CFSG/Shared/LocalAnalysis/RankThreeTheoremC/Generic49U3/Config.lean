module

public import CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3.Config
import CFSG.Mathlib.GroupTheory.GroupAction.ConjAct

namespace CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
open CFSG.LocalAnalysis.RankThreeTheoremC.Generic49U3

public theorem wc_subgroupOf {G : Type} [Group G] [Finite G] {M P : Subgroup G}
    {x : G} (hxM : x ∈ M)
    (hwc : U3LineWC x P) (g : ↥M)
    (hg : (Subgroup.zpowers (⟨x, hxM⟩ : M)).map (MulAut.conj g).toMonoidHom ≤ P.subgroupOf M) :
    (Subgroup.zpowers (⟨x, hxM⟩ : M)).map (MulAut.conj g).toMonoidHom =
      Subgroup.zpowers (⟨x, hxM⟩ : M) := by
  apply map_conj_zpowers_eq_of_mem
  have h1 : (g : G) * x * (g : G)⁻¹ ∈ P := hg ⟨⟨x, hxM⟩, Subgroup.mem_zpowers _, rfl⟩
  have h2 := hwc g (by
    rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
    exact h1)
  have h3 : (g : G) * x * (g : G)⁻¹ ∈ Subgroup.zpowers x := by
    rw [← h2]
    exact ⟨x, Subgroup.mem_zpowers x, rfl⟩
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h3
  refine ⟨m, Subtype.ext ?_⟩
  simpa using hm

end CFSG.LocalAnalysis.RankThreeTheoremC.GL83P3U3RemarkAux
