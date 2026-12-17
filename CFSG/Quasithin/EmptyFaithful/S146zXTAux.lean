module

public import CFSG.Quasithin.EmptyFaithful.F918C7

public section

namespace CFSG.Quasithin.S146zX

theorem isSimpleGroup_kbar_of_isQuasisimple {G : Type} [Group G] {L : Subgroup G}
    (hq : CFSG.IsQuasisimple (↥L ⧸ CFSG.pCore 2 ↥L))
    (hZ : Subgroup.center (↥L ⧸ CFSG.pCore 2 ↥L) = ⊥) : IsSimpleGroup (KBar L) := by
  have h : IsSimpleGroup (↥L ⧸ CFSG.pCore 2 ↥L) :=
    S153G93D.isSimpleGroup_of_quasisimple_center hq hZ
  exact (kbarEquiv L).isSimpleGroup

end CFSG.Quasithin.S146zX
