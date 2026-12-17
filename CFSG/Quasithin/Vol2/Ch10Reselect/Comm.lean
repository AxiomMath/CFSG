module

public import CFSG.Quasithin.Vol2.Ch10SecABasicCent
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin.Vol2.Ch10Reselect

open CFSG.Open CFSG.Blueprint CFSG.Quasithin CFSG.Quasithin.H13 CFSG.QuasithinUnique
open CFSG.Quasithin.Vol2.Ch10 CFSG.Quasithin.Vol2.Ch10.SecA
open scoped IsMulCommutative commutatorElement

variable {G : Type} [Group G] [Finite G] {T L I : Subgroup G}

omit [Finite G] in
theorem fsuUL_le_fsuVM (T L I : Subgroup G) : fsuUL T L I ≤ fsuVM T L I :=
  Subgroup.le_normalizer_iff_commutator_le_left.mp (SecB.L_le_normalizer_fsuVM T L I)

omit [Finite G] in
theorem conjugate_UL_le_fsuVM (T L I : Subgroup G) {t : G} (ht : t ∈ fsuM T L) :
    CFSG.conjugate (fsuUL T L I) t ≤ fsuVM T L I := by
  have h := GH74.GLS.C3.Layer1.Back.conjugate_le_conjugate' (fsuUL_le_fsuVM T L I) t
  rwa [conjugate_fsuVM ht] at h

end CFSG.Quasithin.Vol2.Ch10Reselect
