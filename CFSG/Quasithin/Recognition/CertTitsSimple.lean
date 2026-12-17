
module

public import CFSG.Quasithin.Recognition.CertTitsBase

public import CFSG.Quasithin.Recognition.CertTits
public import CFSG.Quasithin.Recognition.CertPermSimple
public import CFSG.Quasithin.Recognition.CertDataTitsSimple
public import Certificates.Data.CFSGNative.YGroups.ExactCheck
public import Certificates.Data.CFSGNative.Schreier.Check
public meta import CFSG.Open.QuasithinDefs
public meta import CFSG.Quasithin.Recognition.CertTits
public meta import CFSG.Quasithin.Recognition.CertPermSimple
public meta import CFSG.Quasithin.Recognition.CertDataTits
public meta import CFSG.Quasithin.Recognition.CertDataTitsSimple
public meta import Certificates.Data.CFSGNative.YGroups.ExactCheck
public meta import Certificates.Data.CFSGNative.Schreier.Check
public import CFSG.Quasithin.Recognition.CertTitsSimpleInputs
public import Certificates.Certificate8077

public section

namespace CFSG.Quasithin

open CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.Certificates CFSG.Certificates.Native

theorem tits_labelsDivisorOK :
    LabelsDivisorOK 1755 5 (by norm_num) titsLabels ⟨0, by norm_num⟩ :=
  Certificates.certificate8077.2

end CFSG.Quasithin
