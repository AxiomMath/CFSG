module

public import Certificates.Certificate3600

public section

namespace CFSG.EvenSmallLie.UnitarySix.YamadaSec3

open CFSG.RankThree.Native

theorem chS_ok : chS.ok = true := Certificates.certificate3600.2.1

theorem chS_order : chS.order = 32768 := Certificates.certificate3600.2.2.1

theorem chX1_ok : chX1.ok = true := Certificates.certificate3600.2.2.2.1

theorem chX1_order : chX1.order = 4 := Certificates.certificate3600.2.2.2.2.1

theorem chX2_ok : chX2.ok = true := Certificates.certificate3600.2.2.2.2.2.1

theorem chX2_order : chX2.order = 4 := Certificates.certificate3600.2.2.2.2.2.2.1

theorem chX3_ok : chX3.ok = true := Certificates.certificate3600.2.2.2.2.2.2.2.1

theorem chX3_order : chX3.order = 2 := Certificates.certificate3600.2.2.2.2.2.2.2.2.1

theorem chK1_ok : chK1.ok = true := Certificates.certificate3600.2.2.2.2.2.2.2.2.2.1

theorem chK1_order : chK1.order = 25920 := Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.1

theorem chK2_ok : chK2.ok = true := Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.1

theorem chK2_order : chK2.order = 20160 :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chA1_ok : chA1.ok = true := Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chA1_order : chA1.order = 512 :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chA2_ok : chA2.ok = true :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chA2_order : chA2.order = 512 :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chK1A1_ok : chK1A1.ok = true :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chK1A1_order : chK1A1.order = 13271040 :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chK2A2_ok : chK2A2.ok = true :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chL_ok : chL.ok = true :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chL_order : chL.order = 9196830720 :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chB12_ok : chB12.ok = true :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chB12_order : chB12.order = 60 :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chB23_ok : chB23.ok = true :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chB23_order : chB23.order = 60 :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chSJ_ok : chSJ.ok = true :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chSJ_order : chSJ.order = 98304 :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chT1_ok : chT1.ok = true :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chT1_order : chT1.order = 64 :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chT2_ok : chT2.ok = true :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chT2_order : chT2.order = 64 :=
  Certificates.certificate3600.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    |>.2.2.1

end CFSG.EvenSmallLie.UnitarySix.YamadaSec3
