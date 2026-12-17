module

public import CFSG.Quasithin.H13.GoldschmidtC137S6Ctx
public import CFSG.Quasithin.H13.GoldschmidtC137Tail
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

public section

namespace CFSG.Quasithin.H13.U3.GC137

open Subgroup CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Blueprint

variable {G : Type}

namespace S6Ctx

variable [Group G] [Finite G] {X T V L P M : Subgroup G} (h : S6Ctx X T V L P M)
include h

theorem isRankTwoLie2Derived :
    IsRankTwoLie2Derived ((↥L ⧸ CFSG.pCore 2 ↥L) ⧸ Subgroup.center (↥L ⧸ CFSG.pCore 2 ↥L)) := by
  obtain ⟨e⟩ := h.hA6
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (isAlt6_central_quotient e)))))

theorem hB : (L ⊓ centralizer (V : Set G)).subgroupOf X ≤ oTwoPhi (L.subgroupOf X) := by
  rw [h.CLV, ← RankThree.PartTwo.Sec18.pCoreOf_subgroupOf189 h.hLX]
  exact pCoreOf_le_oTwoPhi _

theorem toBaum : BaumCtx X T V L P :=
  ⟨h.hT, h.hprod, h.hL, h.hL2, Or.inl h.hLq, h.isRankTwoLie2Derived, h.hTP, h.hPX, h.hred, h.hVL,
    h.hB⟩

end S6Ctx

end CFSG.Quasithin.H13.U3.GC137
