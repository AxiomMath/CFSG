module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Interface
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Classical
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.Char3Export
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.CompsPD4Rank4
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.CompsPF4Small
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.TriA2Minus
import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.SuzukiReeTitsComps
import CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridgeHolds
import CFSG.HardMathSupport.Solomon.Coordinator.YS08.LieQ.OddTop

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.HardMathSupport.Solomon.Coordinator

public theorem lieComp_holds : LieComp.LieCompAll :=
  LieComp.lieComp_of_classical lieOrderBridge_holds YS08.LieQ.lieQConstrainedInner_three_holds
      (LieComp.d4OuterExport_holds (LieComp.trialityOddA2Comps_of_toral
          LieComp.TriA2.a2PlusComps_holds LieComp.TriA2.a2MinusComps_holds))
      (LieComp.lieCompOn_exceptional
          (LieComp.excRationalLieTypes_of_residualsD LieComp.excRationalLieTypesOuterD_proved
              LieComp.excRationalLieTypesF4Two_holds)
          (LieComp.trialityOuterExport_of (LieComp.trialityOddA2Comps_of_toral
              LieComp.TriA2.a2PlusComps_holds LieComp.TriA2.a2MinusComps_holds))
          (LieComp.excChar3Export_of_outer YS08.LieQ.lieQConstrainedInner_three_holds
              LieComp.excChar3OuterExport_holds))
      (LieComp.lieCompOn_suzukiReeTits
          (LieComp.reeG2Char3Export_of_lieQ lieOrderBridge_holds
              YS08.LieQ.lieQConstrainedInner_three_holds))

end CFSG.LocalAnalysis.GLTheoremA
