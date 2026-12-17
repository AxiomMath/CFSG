module

public import CFSG.Quasithin.Background.D2Fitting
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Centralizer

namespace CFSG.RankThree.S4Free.Stell
open CFSG.Quasithin
variable {V : Type*} [CommGroup V] [Finite V]

public theorem inf_centralizer_fittingOf_le {H : Subgroup (MulAut V)} (hH : Group.IsSolvable H) :
    H ⊓ Subgroup.centralizer (fittingOf H : Set (MulAut V)) ≤ fittingOf H := by
  have hle := CFSG.centralizer_fittingSubgroup_le_fittingSubgroup_of_solvable (G := ↥H) hH
  rintro g ⟨hgH, hg⟩
  have hmem : (⟨g, hgH⟩ : ↥H) ∈
      Subgroup.centralizer (CFSG.fittingSubgroup ↥H : Set ↥H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro f hf
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hg (f : MulAut V) ⟨f, hf, rfl⟩)
  exact ⟨_, hle hmem, rfl⟩

end CFSG.RankThree.S4Free.Stell
