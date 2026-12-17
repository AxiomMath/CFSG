module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec5Statements
import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Basic

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec5_t_mem_centerIn [Finite G] (h52b : Asc82Lemma52b) {t : G} {L : Subgroup G}
    (h : Sec5Setting G t L) : t ∈ centerIn L := by
  obtain ⟨htL, -⟩ := h52b G t L h
  rw [sec5_mem_centerIn_iff]
  refine ⟨htL, fun y hy => ?_⟩
  have hyC : y ∈ centralizer ({t} : Set G) := h.component.le hy
  exact (Subgroup.mem_centralizer_singleton_iff.mp hyC).symm

end CFSG.OddStandard.SmallF3.Omega
