module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
import CFSG.GroupTheory.ElementaryAbelianTransport

namespace CFSG.Quasithin.BlueprintB2
open CFSG
variable {G : Type*} [Group G]

public theorem isElementaryAbelian_of_le {p : ℕ} {A B : Subgroup G} (hAB : A ≤ B)
    (hB : IsElementaryAbelian p B) : IsElementaryAbelian p A :=
  CFSG.IsElementaryAbelian.of_le hB hAB

end CFSG.Quasithin.BlueprintB2

namespace CFSG.RankThree.PartOne.Equivariance

public theorem isElementaryAbelian_map {p : ℕ} {R S : Type*} [Group R] [Group S] {A : Subgroup R}
    (hA : IsElementaryAbelian p A) (f : R →* S) : IsElementaryAbelian p (A.map f) :=
  CFSG.IsElementaryAbelian.subgroup_map hA _

end CFSG.RankThree.PartOne.Equivariance

namespace CFSG.RankThree.PartOne.K159F

public theorem isElemAb_of_le {p : ℕ} {G : Type*} [Group G] {A K : Subgroup G}
    (hA : IsElementaryAbelian p ↥A) (hKA : K ≤ A) : IsElementaryAbelian p ↥K :=
  CFSG.IsElementaryAbelian.of_le hA hKA

end CFSG.RankThree.PartOne.K159F

namespace CFSG.GH74.GLS.IVK.Proofs2

public theorem isElementaryAbelian_of_mulEquiv {p : ℕ} {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    [hH : CFSG.IsElementaryAbelian p H] : CFSG.IsElementaryAbelian p G :=
  CFSG.IsElementaryAbelian.of_mulEquiv e.symm inferInstance

end CFSG.GH74.GLS.IVK.Proofs2

namespace CFSG.LocalAnalysis.SymplecticFourStandard.OneAxisWeakClosure
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type*} {G' : Type*} [Group G] [Group G']

public theorem elemAb_map {H : Subgroup G} (hH : IsElementaryAbelian 2 H) (f : G →* G') :
    IsElementaryAbelian 2 (H.map f) := CFSG.IsElementaryAbelian.subgroup_map hH _

end CFSG.LocalAnalysis.SymplecticFourStandard.OneAxisWeakClosure

namespace CFSG.RankThree.PartOne

public theorem isElementaryAbelian_of_equiv {p : ℕ} {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (hX : IsElementaryAbelian p X) : IsElementaryAbelian p Y :=
  CFSG.IsElementaryAbelian.of_mulEquiv e hX

end CFSG.RankThree.PartOne
