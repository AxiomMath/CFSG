module

public import CFSG.Quasithin.Vol2.Ch10StatementsInputs

public section

namespace CFSG.Quasithin.Vol2.Ch10

open CFSG.Open CFSG.Blueprint CFSG.Quasithin CFSG.Quasithin.H13
open CFSG.Assembly.LowTwoRank (StatedSL)
open scoped IsMulCommutative

namespace CW

variable {G : Type} [Group G] [Finite G] {T L I : Subgroup G}

omit [Finite G] in
theorem fsuV_le_of {Vp : Subgroup G}
    (hV : Sub326iii T L I ∧ Vp = fsuVM T L I ∨ ¬ Sub326iii T L I ∧ Vp = fsuV T I) :
    fsuV T I ≤ Vp := by
  rcases hV with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact le_conjClosure _ _
  · exact le_rfl

end CW

theorem tmpL6_3_2_10_eight_of
    (h : ∀ (G : Type) [Group G] [Finite G] (T L V₀ : Subgroup G), FSU G T L V₀ →
      thompsonJ T ≤ Subgroup.centralizer (conjClosure V₀ T : Set G) →
      ∀ S : Subgroup G, IsPGroup 2 ↥S → thompsonJ T ≤ S →
        thompsonJ T = thompsonJ S ∧
          Subgroup.normalizer (S : Set G) ≤ Subgroup.normalizer (conjClosure L T : Set G)) :
    TmpL6_3_2_10_eight :=
  fun G _ _ T L I _ hfsu hV hJ S hS hJS =>
    h G T L I hfsu (hJ.trans (Subgroup.centralizer_le (CW.fsuV_le_of hV))) S hS hJS

end CFSG.Quasithin.Vol2.Ch10
