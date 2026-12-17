module

public import CFSG.RankThree.PartTwo.Sec4.Sporadic.M12Sig
import CFSG.RankThree.PartTwo.KFacts.KS14Orders

namespace CFSG.RankThree.PartTwo.Sec14.Proof1413Res3
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.GH74.M12.Hyp (G12)
open CFSG.RankThree.PartTwo.Sec4.Sporadic.M12Sig (V ai tbl_ai isPGroup_V A_le_normalizer_V le_V_of_mem_invariant z_mem_A card_C)
open scoped commutatorElement

public theorem ai_ne_one (i : Fin 3) :
    ai i ≠ 1 := by
  intro h
  have h1 := card_C i
  have h2 : Subgroup.centralizer ({ai i} : Set G12) = ⊤ := by
    rw [h]
    exact Subgroup.eq_top_iff' _ |>.mpr fun g =>
      Subgroup.mem_centralizer_singleton_iff.mpr (Commute.one_right g)
  rw [h2, Subgroup.card_top, KFacts.KS14.card_nativeM12] at h1
  norm_num at h1

end CFSG.RankThree.PartTwo.Sec14.Proof1413Res3
