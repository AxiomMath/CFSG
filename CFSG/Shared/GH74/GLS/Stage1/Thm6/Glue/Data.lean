module

public import CFSG.GH74.GLS.Stage1.Thm6.Glue.Data
public import CFSG.GH74.GLS.Stage1.Thm6.Sec12b.Statements129

namespace CFSG.GH74.GLS.Stage1.Thm6.Glue
open Subgroup
open CFSG
open CFSG.GH74.GLS.Stage1.Thm6
open CFSG.GH74.GLS.Stage1.Thm6.Sec12b
variable {G : Type} [Group G] {x : G} {Kb : Subgroup (CentralizerBar x)} [Kb.Normal] {T : Subgroup G}

public theorem ip_P_closed (x : G) (Kb : Subgroup (CentralizerBar x)) [Kb.Normal] (T : Subgroup G) :
    IP_P_closed x T (Pg x Kb T) := by
  intro c hc v hv hcv
  have hvC : v ∈ Cx x := ((mem_Kg x Kb).1 hv.2).1
  refine ⟨hcv, (mem_Kg x Kb).2 ⟨mul_mem (mul_mem hc hvC) (inv_mem hc), ?_⟩⟩
  rw [pr_mul x (mul_mem hc hvC) (inv_mem hc), pr_mul x hc hvC, pr_inv x hc]
  exact (inferInstance : Kb.Normal).conj_mem _ ((mem_Kg x Kb).1 hv.2).2 _

end CFSG.GH74.GLS.Stage1.Thm6.Glue
