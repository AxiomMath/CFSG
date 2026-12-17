module

public import Certificates.Certificate3601

public section

namespace CFSG.EvenSmallLie.UnitarySix.YamadaSec3

open CFSG.RankThree.Native

theorem chA3_ok : chA3.ok = true := Certificates.certificate3601.2.2.2.2.2.1

theorem chA3_order : chA3.order = 4096 := Certificates.certificate3601.2.2.2.2.2.2.1

theorem chA4_ok : chA4.ok = true := Certificates.certificate3601.2.2.2.2.2.2.2.1

theorem chA4_order : chA4.order = 16 := Certificates.certificate3601.2.2.2.2.2.2.2.2.1

theorem chX8_ok : chX8.ok = true := Certificates.certificate3601.2.2.2.2.2.2.2.2.2.1

theorem chX8_order : chX8.order = 4 := Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.1

theorem chSig_ok : chSig.ok = true := Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.1

theorem chSig_order : chSig.order = 6 :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chLam_ok : chLam.ok = true := Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chLam_order : chLam.order = 60 :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chZ2S_ok : chZ2S.ok = true :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chZ2S_order : chZ2S.order = 8 :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chX6Z_ok : chX6Z.ok = true :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chX6Z_order : chX6Z.order = 32 :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chZ_ok : chZ.ok = true :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chZ_order : chZ.order = 2 :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chX1Z_ok : chX1Z.ok = true :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chP2_ok : chP2.ok = true :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem chP2_order : chP2.order = 1474560 :=
  Certificates.certificate3601.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

end CFSG.EvenSmallLie.UnitarySix.YamadaSec3
