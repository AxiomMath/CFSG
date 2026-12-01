module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtFamJ4M2Main
public import CFSG.Quasithin.EmptyFaithful.GoldschmidtJ4OvMain
public import CFSG.Quasithin.EmptyFaithful.GoldschmidtA312Rest2J4

public section

namespace CFSG.Quasithin.A38c17

theorem a312ResidualRest2_holds :
    A312ResidualRest2 :=
  a312ResidualRest2_of_j4
    (J4Ov.j4OvergroupLocal_holds CFSG.QuasithinUnique.Ch1.SporLat.M24.m24Lat_of_cert)
    J4Fam.j4M2Residual

end CFSG.Quasithin.A38c17

