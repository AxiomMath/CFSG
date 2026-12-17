module

public import CFSG.HardMathSupport.Timmesfeld.Tables.Multiplier.Identify
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverList

namespace CFSG.HardMathSupport.Timmesfeld.Coordinator

public theorem sporadicMultipliers_of_census
    (h : CFSG.RankThree.PartTwo.Sec4.Census.SporadicMultipliers) :
    Tables.Multiplier.SporadicMultipliers :=
  ⟨fun s => by rw [h.1 s]; cases s <;> rfl, h.2⟩

end CFSG.HardMathSupport.Timmesfeld.Coordinator
