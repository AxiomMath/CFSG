module

public import CFSG.Quasithin.Vol2.Ch10StatementsA
public import CFSG.Quasithin.Vol2.Ch10StatementsInputs

namespace CFSG.Quasithin.Vol2.Ch10.SecA
open CFSG.Open
open CFSG.Quasithin
open CFSG.Quasithin.H13
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {L : Subgroup G} {I : Subgroup G}

public theorem fsuCVM_eq_bot_of_thompsonJ (h3210 : TmpL6_3_2_10_nine) (hyp : Ch10.Hyp10 G T L I)
    (hJ : thompsonJ T ≤ Subgroup.centralizer (fsuVM T L I : Set G)) : fsuCVM T L I = ⊥ := by
  by_cases hs : Sub326iii T L I
  · exact (h3210 G T L I (fsuVM T L I) hyp.fsu (Or.inl ⟨hs, rfl⟩) hJ).2
  · have hVV : fsuV T I = fsuVM T L I := by
      obtain ⟨hab, -, -, -, -, -, hc⟩ := hyp.three
      rcases hc with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨he, hsum, h5⟩
      · exact h
      · exact h
      · exact absurd ⟨hyp.lt, hab, he, hsum, h5⟩ hs
    exact (h3210 G T L I (fsuVM T L I) hyp.fsu (Or.inr ⟨hs, hVV.symm⟩) hJ).2

end CFSG.Quasithin.Vol2.Ch10.SecA
