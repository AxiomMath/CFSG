module

public import CFSG.RankThree.PartTwo.Sec21.FF79Sec3L4Defs
import CFSG.RankThree.PartTwo.Sec21.FF79Sec3L4KA5

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
open CFSG.RankThree.PartTwo.Sec21
variable {G : Type} [Group G] [Finite G] {b : G} {J : Subgroup G} {A : Subgroup G} {a : G}

public theorem sec34_K1_a5 (hU : FF79Sec34UFacts b a J A) (hK : IsLnq 2 2 2 (Lay (J ⊓ Cen a))) :
    Nonempty ((Lay (J ⊓ Cen a)).subgroupOf (CenS (U34 b a J A)) ≃*
      alternatingGroup (Fin 5)) := by
  obtain ⟨e⟩ := nonempty_equiv_alt5_of_isLnq hK
  exact ⟨(Subgroup.subgroupOfEquivOfLe hU.K_cen_U).trans e⟩

end CFSG.RankThree.PartTwo.Sec21.FF79.H4
