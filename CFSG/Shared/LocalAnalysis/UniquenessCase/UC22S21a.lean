module

public import CFSG.LocalAnalysis.UniquenessCase.UC22S21a
public import CFSG.Quasithin.Background.F1Models
import CFSG.LocalAnalysis.UniquenessCase.UC22P20d

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem shape_conj {M L K : Subgroup G} (hK : K ∈ conjSetOf M L) {n : ℕ}
    (hshape : IsL2 (Bar2 L) n ∨ IsSz (Bar2 L) n) :
    IsL2 (Bar2 K) n ∨ IsSz (Bar2 K) n := by
  obtain ⟨g, -, rfl⟩ := hK
  obtain ⟨e⟩ := uc22p20d_bar2_conj g L
  exact hshape.imp (fun h => CFSG.Blueprint.LieModel.of_mulEquiv e h)
    (fun h => CFSG.Blueprint.LieModel.of_mulEquiv e h)

end CFSG.LocalAnalysis.UniquenessCase.UC22
