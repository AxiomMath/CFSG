module

public import CFSG.GH74.Generic.S3.L3Class
import CFSG.Assembly.GL83LieDefs
import CFSG.LocalAnalysis.ComponentInitial.LinearCoverModel

namespace CFSG.GH74.Generic.BProg.B3.LocBalL3Lin
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
open Subgroup
open Matrix
open scoped MatrixGroups commutatorElement
variable {F : Type} [Field F]

public theorem singleInv_proj (h2 : (2 : F) ≠ 0) : S3.SingleInv (projectiveSL 3 F) :=
  S3.SingleInv.of_mulEquiv
    ((CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj 3 F).symm.trans
      (LinearCover.projectiveSpecialLinearEquivProjectiveSL 3 F))
    (S3.singleInv_psl h2)

end CFSG.GH74.Generic.BProg.B3.LocBalL3Lin
