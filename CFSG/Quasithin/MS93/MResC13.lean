module

public import CFSG.Quasithin.MS93.MResDefs
public import CFSG.Quasithin.MS93.ASC134Ord
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.Quasithin.MS93.MRes

open CFSG.QuasithinUnique CFSG.Quasithin
open CFSG.Open hiding StatedSL StatedSp
open CFSG.Assembly.LowTwoRank (StatedSL StatedSp)
open scoped Pointwise

section Order

variable {G : Type} [Group G]

theorem notSL3Big_of_isModO2Surj_two {L : Subgroup G} {F : Type} [Field F] [Fintype F]
    (hF : Fintype.card F = 2) {α : ↥L →* ↥(StatedSL 3 F)} (hα : IsModO2Surj L α) :
    NotSL3Big L := by
  rintro ⟨n, F', _, _, α', hn, hF', hα'⟩
  have h1 := Vol2.Ch11.SecA.card_quot_of_modO2Surj hα
  have h2 := Vol2.Ch11.SecA.card_quot_of_modO2Surj hα'
  rw [card_statedSL3_eq (n := 1) (by rw [hF, pow_one])] at h1
  rw [card_statedSL3_eq hF'] at h2
  have h3 := le_sl3Order hn
  norm_num at h1
  omega

end Order

end CFSG.Quasithin.MS93.MRes
