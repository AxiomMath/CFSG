module

public import CFSG.Quasithin.H13.NQCatT3Holds
public import CFSG.Quasithin.H13.KGFactT3J4

public section

namespace CFSG.Quasithin.H13.NQCat.T3

theorem factType513Three_holds :
    H13.FactType513Three :=
  factType513Three_of_j4 (CFSG.Quasithin.H13.KGT3J4.factType513ThreeJ4_holds
    CFSG.QuasithinUnique.Ch1.SporLat.M24.m24Lat_of_cert)

end CFSG.Quasithin.H13.NQCat.T3
