module

public import CFSG.Monster.B.Final.PinnedBOrder
public import CFSG.LocalAnalysis.ComponentClassification.BMCaseCbar
public import CFSG.LocalAnalysis.ComponentClassification.SporadicSchreierDispatch
public import CFSG.LocalAnalysis.ComponentInitial.AlternatingOuterBound
public import Certificates.Certificate2051
public import Certificates.Certificate2055
public import Certificates.Certificate2057
public import Certificates.Certificate2058
public import Certificates.Certificate2059
public import Certificates.Certificate2060
public import Certificates.Certificate3014
public import Certificates.Certificate3019
public import Certificates.Certificate3026
public import Certificates.Certificate3027
public import Certificates.Certificate3028
public import Certificates.Certificate3048
public import Certificates.Certificate3049
public import Certificates.Certificate3050
public import Certificates.Certificate3051
public import Certificates.Certificate3103
public import Certificates.Certificate3109
public import Certificates.Certificate3115
public import Certificates.Certificate6001
public import Certificates.Certificate6002
public import Certificates.Certificate6003
public import Certificates.Certificate6004
public import Certificates.Certificate6007
public import Certificates.Certificate16026
public import CFSG.Assembly.OrderReductions.InvertedSubgroup
public import CFSG.Assembly.OrderReductions.OddInversion
public import CFSG.Sporadic.Schreier.RuLocal
public import CFSG.Sporadic.SchreierLemmas.FrattiniProfile

public section

namespace CFSG.Sporadic.BSchreier

open CFSG.Blueprint CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification.SporadicSchreierDispatch

noncomputable def nativeBEquivCbar :
    NativeSporadic.B ≃* CFSG.Monster.B.Cbar :=
  (CFSG.Monster.B.pinned_B_explicit_native_isomorphism_simplicity_and_order.2.1.choose).trans
    (MulEquiv.inv' CFSG.Monster.B.Cbar).symm

end CFSG.Sporadic.BSchreier
