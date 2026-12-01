module


public import Certificates.Kernel.A312He.Final

public section

open CFSG.QuasithinUnique.Ch1.SporLat.He CFSG.Quasithin

public section

namespace Certificates

open CFSG.QuasithinUnique.Ch1.SporLat.He CFSG.Quasithin in
theorem certificate4167 :
    CFSG.Quasithin.A312He.HeHatFacts ((heCtx (inferInstance : HeOverFacts)).Y 3) ∧
      CFSG.Quasithin.A312He.HeHatFacts ((heCtx (inferInstance : HeOverFacts)).Y 4) ∧
      CFSG.Quasithin.A312He.HeExtFacts ((heCtx (inferInstance : HeOverFacts)).Y 7) :=
  CFSG.KD.A312He.he4167

end Certificates
