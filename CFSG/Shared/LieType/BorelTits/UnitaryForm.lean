module

public import CFSG.LieType.BorelTits.UnitaryForm
public import CFSG.LocalAnalysis.ComponentInitial.LinearUnitaryField

namespace CFSG.RankThree.PartOne.SEITZ11.G2Seven
open CFSG.LieType.BorelTits
open CFSG.LocalAnalysis.ComponentInitial
variable {L : Type} [Field L] [Finite L] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP L p]

public theorem bar_eq (h : UnitaryFieldData p f L) (c : L) : h.bar c = unitaryInvolution L p f c := by
  rw [UnitaryFieldData.bar_apply, unitaryInvolution_apply]

end CFSG.RankThree.PartOne.SEITZ11.G2Seven
