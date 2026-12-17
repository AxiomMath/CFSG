module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec8T84F1Defs
import CFSG.GroupTheory.ElementaryAbelianTransport

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public lemma sec8t84_F2_isElemAb2 (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    IsElemAb2 F2 4 := by
  have hcard : Nat.card F2 = 2 ^ 4 := by
    rw [D.F2_eq, Subgroup.card_map_of_injective (MulAut.conj t).injective, D.mod1.F_e16.2]
  refine ⟨?_, hcard⟩
  rw [D.F2_eq]
  exact D.mod1.F_e16.1.map (MulAut.conj t).toMonoidHom

end CFSG.OddStandard.SmallF3.Omega
