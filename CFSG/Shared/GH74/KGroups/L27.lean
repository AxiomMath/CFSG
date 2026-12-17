module

public import CFSG.GH74.KGroups.L27Inputs
public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
import CFSG.GH74.KGroups.L27

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.GH74.KGroups
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22 (IsL3)

public theorem w183L32Model {Y : Type} [Group Y]
    (L : Subgroup Y) (hL : IsL3 ↥L 1) :
    ∃ M : AutModel ↥L (Equiv.Perm (Fin 8)), M.P = L27.QP.originalSubgroup ∧
      M.A = L27.QA.originalSubgroup ∧ Nat.card M.A = 2 * Nat.card M.P := by
  obtain ⟨e⟩ := L27.equiv_of_lieModel3 hL
  obtain ⟨M, hP, hA⟩ := L27.autModel e
  refine ⟨M, hP, hA, ?_⟩
  rw [hP, hA, card_group _ L27.QA_ok, card_group _ L27.QP_ok, L27.QA_valid.2, L27.QP_valid.2]

end CFSG.LocalAnalysis.WeakClosure81
