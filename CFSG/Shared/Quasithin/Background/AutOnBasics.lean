module

public import CFSG.Quasithin.Background.Basic
import CFSG.Quasithin.Background.AutOnBasics

namespace CFSG.Quasithin.H13
open scoped IsMulCommutative Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem autOn_map_conj {V X : Subgroup G} {u : G} (hu : u ∈ Subgroup.normalizer (V : Set G)) :
    autOn (X.map (MulAut.conj u).toMonoidHom) V =
      (autOn X V).map (MulAut.conj (conjAct V ⟨u, hu⟩)).toMonoidHom :=
  CFSG.Quasithin.AutOn.autOn_map_conj hu

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13
open scoped IsMulCommutative
variable {G : Type} [Group G]

public theorem autOn_le_normalizer {L T V : Subgroup G} (_hL : L ≤ Subgroup.normalizer (V : Set G))
    (_hT : T ≤ Subgroup.normalizer (V : Set G)) (hTL : T ≤ Subgroup.normalizer (L : Set G)) :
    autOn T V ≤ Subgroup.normalizer (autOn L V : Set (MulAut ↥V)) :=
  CFSG.Quasithin.AutOn.autOn_le_normalizer_autOn hTL

end CFSG.Quasithin.H13
