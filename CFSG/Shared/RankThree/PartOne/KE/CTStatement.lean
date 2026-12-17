module

public import CFSG.LieType.Chevalley.WeylRoots
public import CFSG.RankThree.PartOne.KE8F.E8Lat
import CFSG.RankThree.PartOne.KE.CTStatement

namespace CFSG.RankThree.PartOne.KE8F
open Matrix
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.RankThree.Lattice
open CFSG.RankThree.PartOne.KE
open scoped Matrix Pointwise MatrixGroups

public theorem e8P4_weylImage (u : Fin Tag.E8.rank → ℤ) :
    (coxeterSystem Tag.E8).wordProd e8P4WW • u = e8P4V *ᵥ u := by
  rw [wordProd_smul_eq_wordMat_mulVec, e8P4_wordMat]

end CFSG.RankThree.PartOne.KE8F
