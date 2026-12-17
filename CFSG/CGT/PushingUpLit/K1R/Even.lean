module

public import CFSG.CGT.PushingUpLit.K1R.Defs
public import CFSG.LocalAnalysis.EvenBN.GMSK.CatEven
import CFSG.CGT.PushingUpLit.CGT6K1.InnerEven

public section

namespace CFSG.CGT.PushingUpLit.K1R

open Subgroup CFSG.Blueprint CFSG.LocalAnalysis.EvenBN.GMSK CFSG.LocalAnalysis.EvenBN.GMSK.CatEven
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)


theorem innerKernelSelector_evenLieType : InnerKernelSelector fun D _ => EvenLieType D :=
  InnerKernelSelector.of_false fun _ _ _ hDs heven _ hn K _ _ hK α hα hin S hSα hSn hSK _ =>
    CGT6K1.even_lie_type_no_inner_datum hDs heven hn K hK α hα hin S hSα hSn hSK

end CFSG.CGT.PushingUpLit.K1R
