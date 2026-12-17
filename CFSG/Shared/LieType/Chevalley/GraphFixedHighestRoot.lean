module

public import CFSG.Blueprint.ChevalleyWeyl
public import CFSG.RankThree.Lattice.SteinbergBIListMatrix
import CFSG.LieType.Chevalley.GraphFixedHighestRoot

namespace CFSG.RankThree.PartTwo.Sec8.LangTwistedProof
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
variable {L : Type} [Field L]

public theorem diagramMap_commute_xUnit_two (c : L) :
    diagramMap TwistTag.D4 L * xUnit TwistTag.D4.tag L 2 c =
      xUnit TwistTag.D4.tag L 2 c * diagramMap TwistTag.D4 L := by
  have h := twistHom_xUnit TwistTag.D4 L (RingHom.id L) 2 c
  rw [twistHom_id_eq, RingHom.id_apply] at h
  rw [← mul_inv_eq_iff_eq_mul, h]
  rfl

end CFSG.RankThree.PartTwo.Sec8.LangTwistedProof

namespace CFSG.RankThree.PartTwo.Sec8.LangTwistedProof
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
variable {L : Type} [Field L]

public theorem diagramMap_commute_yUnit_two (c : L) :
    diagramMap TwistTag.D4 L * yUnit TwistTag.D4.tag L 2 c =
      yUnit TwistTag.D4.tag L 2 c * diagramMap TwistTag.D4 L := by
  have h := twistHom_yUnit TwistTag.D4 L (RingHom.id L) 2 c
  rw [twistHom_id_eq, RingHom.id_apply] at h
  rw [← mul_inv_eq_iff_eq_mul, h]
  rfl

end CFSG.RankThree.PartTwo.Sec8.LangTwistedProof
