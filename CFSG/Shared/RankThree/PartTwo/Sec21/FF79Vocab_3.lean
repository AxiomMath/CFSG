module

public import CFSG.RankThree.PartTwo.Sec21.FF79Vocab
import CFSG.Open.StatedZModTwo

namespace CFSG.RankThree.PartTwo.Sec21.FF81
open CFSG.RankThree.PartTwo.Sec21.FF79
open Subgroup

public theorem isLnq_of_mulEquiv_gl_three_two {G : Type} [Group G] {K : Subgroup G}
    (e : K ≃* GL (Fin 3) (ZMod 2)) : IsLnq 3 2 1 K :=
  CFSG.Open.StatedAPI.statedClassicalModel_psl_of_mulEquiv_statedSL_zmod_two le_rfl
    (e.trans (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr
      (CFSG.Open.StatedAPI.statedSL_eq_top_of_card_two (K := ZMod 2) (by simp) 3).symm)))

end CFSG.RankThree.PartTwo.Sec21.FF81
