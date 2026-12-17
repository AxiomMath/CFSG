module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatRuCertificateInputs
public import CFSG.LocalAnalysis.QuasithinUnique.K1.SporadicRuInputs

namespace CFSG.KD.E68S4215
open CFSG.QuasithinUnique.Ch1.SporLat
open CFSG.QuasithinUnique.K1.SporadicPerm
set_option maxRecDepth 100000

public theorem ru_SLPL : RuCert.ruSLPL = ruSLP := by
  have hp : RuCert.ruProgL = ruProg := by decide
  have ha : RuCert.ruTaL = ruTa := rfl
  have hb : RuCert.ruTbL = ruTb := rfl
  unfold RuCert.ruSLPL ruSLP
  rw [hp, ha, hb]

end CFSG.KD.E68S4215
