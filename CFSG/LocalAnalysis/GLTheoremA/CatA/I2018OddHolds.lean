module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.I2018Facts
public import CFSG.LocalAnalysis.GLTheoremA.CatC.LieCompHolds
import CFSG.Shared.HardMathSupport.Solomon.Coordinator.LieComp.Exc.TriA2Minus

public section

namespace CFSG.LocalAnalysis.GLTheoremA.I2018


theorem i2018OddB3_holds : I2018OddB3 := fun r _ _ => kdChevDownQ_three_of_lieComp lieComp_holds r

end CFSG.LocalAnalysis.GLTheoremA.I2018

end
