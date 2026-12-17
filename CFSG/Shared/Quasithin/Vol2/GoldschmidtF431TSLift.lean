module

public import CFSG.Quasithin.Vol2.GoldschmidtF431AGLie
public import CFSG.Quasithin.Vol2.GoldschmidtF431TSLift

namespace CFSG.Quasithin.H13.F431.G2
open CFSG.Quasithin
open CFSG.Quasithin.H13.F431
open CFSG.Quasithin.H13.F431.Lift

public theorem iK_eq_innK {D : Type} [Group D] (A : LieAmalgamExt D)
    (hgen : (MulAut.conj : D →* MulAut D).range ≤ A.K) :
    iK A hgen = AG.innK A hgen := MonoidHom.ext fun _ => rfl

end CFSG.Quasithin.H13.F431.G2
