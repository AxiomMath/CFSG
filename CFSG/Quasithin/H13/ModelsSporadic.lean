module

public import CFSG.Quasithin.Recognition.ModelBridgesJ3
public import CFSG.Sporadic.HS
public import CFSG.Sporadic.Ru
public meta import CFSG.Open.QuasithinDefs
public meta import CFSG.Blueprint.NativeSporadic
public meta import CFSG.Quasithin.Recognition.ModelBridgesJ3
import all CFSG.Blueprint.NativeSporadic
public import Certificates.Certificate7033
public import CFSG.Sporadic.Th.F2Spec

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Blueprint.NativeSporadic CFSG.Quasithin

theorem hs_entries₁ : nativeModeOneEntries HSSeed1 = quasithinDigits quasithinHSData1 := by
  decide +kernel

theorem hs_entries₂ : nativeModeOneEntries HSSeed2 = quasithinDigits quasithinHSData2 := by
  decide +kernel

end CFSG.Quasithin.H13
