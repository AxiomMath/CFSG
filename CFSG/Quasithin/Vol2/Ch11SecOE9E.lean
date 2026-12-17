module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListSp4
public import CFSG.Quasithin.Background.A1bGroups

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecE3.Lie3

open CFSG.Open CFSG.Quasithin CFSG.Assembly.LowTwoRank CFSG.QuasithinUnique.Setup.X7a
open CFSG.LocalAnalysis.ComponentInitial.SymplecticFlag (proj projUnipotent)
open CFSG.QuasithinUnique.Vol2Native.A312L (blkN blkN_surjective blkN_ker_isPGroup)

namespace Sp4

variable {G : Type} [Group G] [Finite G]

theorem le_normalizer_perfectCore {T P : Subgroup G}
    (h : T ≤ Subgroup.normalizer (P : Set G)) :
    T ≤ Subgroup.normalizer (perfectCore P : Set G) := by
  intro t ht
  rw [← A1b.conjSub_eq_iff_mem_normalizer, A1b.conjSub, map_perfectCore,
    ← A1b.conjSub, A1b.conjSub_eq_iff_mem_normalizer.mpr (h ht)]

end Sp4

end CFSG.Quasithin.Vol2.Ch11.SecE3.Lie3
