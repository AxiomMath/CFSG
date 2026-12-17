module

public import CFSG.CGT.Timmesfeld75.L2Defs
public import CFSG.Quasithin.Background.JonesParshallSL2

namespace CFSG.RankThree.GF2n.Tim81.Sec2
open scoped MatrixGroups
open CFSG.Quasithin.JonesParshall
open CFSG.CGT.Timmesfeld75
variable {F : Type} [Field F] [Fintype F] [CharP F 2]

omit [Fintype F] [CharP F 2] in
public theorem uMat_eq_utriElt (t : F) : uMat t = (utriElt t : SL(2, F)) := rfl

end CFSG.RankThree.GF2n.Tim81.Sec2
