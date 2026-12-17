module

public import CFSG.LocalAnalysis.StandardType.PhanELocalCls
public import CFSG.LocalAnalysis.StandardType.PhanELocalAdm

public section

namespace CFSG.ClassicalInvolution.Phan.PhanE

open CFSG.Monster.B.Geometry Module

variable {K : Type} [Field K] [Finite K] (f : ℕ) [CharP K 2]

@[expose] noncomputable def jShift (v : Fin 4 → K) : Fin 4 → K :=
  ![0, 0, sg K f (v 0), sg K f (v 1)]

@[expose] noncomputable def D22x : ClsData K where
  ok _ := True
  good c M := c.comap rho ≠ Vsub 4 2 ⊔ Submodule.span K (jShift f '' (M : Set (Fin 4 → K)))

omit [Finite K] [CharP K 2] in
private theorem plh_blockU_a3_22x_block1 (x : FlagK K 4) :
    blockU K 4 [0, 2, 4] x.E 1 1 = x.E 1 ⊔ Vsub (K := K) 4 2 := by
  have h4 : ([0, 2, 4] : List ℕ).getD 2 0 = 4 := rfl
  have h2 : ([0, 2, 4] : List ℕ).getD 1 0 = 2 := rfl
  rw [blockU, h4, h2, Vsub_self, inf_top_eq]

omit [Finite K] [CharP K 2] in
private theorem plh_blockU_a3_22x_block0 (x : FlagK K 4) :
    blockU K 4 [0, 2, 4] x.E 0 1 = x.E 3 ⊓ Vsub (K := K) 4 2 := by
  have h2 : ([0, 2, 4] : List ℕ).getD 1 0 = 2 := rfl
  have h0 : ([0, 2, 4] : List ℕ).getD 0 0 = 0 := rfl
  rw [blockU, h2, h0, Vsub_zero, sup_bot_eq]

theorem genSet_a3_22x_eq :
    set22x K f = admSet (AdmS (D22x (K := K) f)) := by
  ext x
  simp only [set22x, Set.mem_ofPred_eq, admSet, AdmS, D22x, true_and]
  rw [plh_mem_farSet_a3_22p_iff (K := K) x,
    plh_blockU_a3_22x_block1 (K := K) x,
    plh_blockU_a3_22x_block0 (K := K) x,
    Submodule.comap_map_eq (rho (K := K)) (x.E 1), ker_rho (K := K)]
  exact Iff.rfl

end CFSG.ClassicalInvolution.Phan.PhanE

end
