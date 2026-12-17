module

public import CFSG.Quasithin.Background.B3Named
public import CFSG.Quasithin.EmptyFaithful.A38c5FmDefs

namespace CFSG.Quasithin.A38c6
open CFSG.Quasithin.A38c5.Fm

public theorem b3c_dsub_eq : B3.Dsub 8 = D8 := by
  unfold B3.Dsub B3.Am D8
  congr 1
  ext g
  simp only [B3.gensAm, List.mem_map, List.mem_range, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have : i < 4 := by omega
    interval_cases i
    · left; decide
    · right; left; decide
    · right; right; left; decide
    · right; right; right; decide
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩

end CFSG.Quasithin.A38c6
