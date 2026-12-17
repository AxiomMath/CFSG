module

public import CFSG.RankThree.PartOne.SEITZQ1.AmbientPlane
public import CFSG.RankThree.PartOne.SEITZQ1.Consumer
import CFSG.Shared.RankThree.PartOne.SEITZQ1.AmbientPlane

public noncomputable section

namespace CFSG.RankThree.PartOne.SEITZQ1

open Matrix CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.RankThree.PartOne.KLR CFSG.LocalAnalysis.ComponentInitial CFSG.ClassicalGroups.UnitaryFlag
open scoped MatrixGroups

section Final


theorem exc2F4NonsplitPhi2_holds :
    CFSG.RankThree.PartOne.SEITZ2.Exc2F4NonsplitPhi2 :=
  exc2F4NonsplitPhi2_of_ambient fun _ K _ _ _ hm hK => phi2Ambient_of_card hm K hK

end Final

end CFSG.RankThree.PartOne.SEITZQ1
