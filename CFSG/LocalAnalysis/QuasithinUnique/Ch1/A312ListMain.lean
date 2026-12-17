module

public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListFamilies
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListAlt
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListLinear
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListL2
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListL3
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListHat
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListSp4
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListL2sq
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListAlt7
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListG2
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListD4
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListL4L5
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListTits
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListF4
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListBender
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListSU3
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListM12
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.A312ListM11
public import Certificates.Certificate13
public import Certificates.Certificate14
public import Certificates.Certificate15
public import Certificates.Certificate16
public import Certificates.Certificate17
public import Certificates.Certificate18
public import Certificates.Certificate19
public import Certificates.Certificate20
public import Certificates.Certificate21
public import Certificates.Certificate22
public import Certificates.Certificate23
public import Certificates.Certificate24
public import Certificates.Certificate25
public import Certificates.Certificate26
public import Certificates.Certificate27
public import Certificates.Certificate28
public import Certificates.Certificate29
public import Certificates.Certificate30
public import Certificates.Certificate31
public import Certificates.Certificate32
public import Certificates.Certificate33
public import Certificates.Certificate34
public import Certificates.Certificate35
public import Certificates.Certificate36
public import Certificates.Certificate37
public import Certificates.Certificate38
public import Certificates.Certificate39
public import Certificates.Certificate40
public import Certificates.Certificate41
public import Certificates.Certificate43
public import Certificates.Certificate45
public import Certificates.Certificate46
public import Certificates.Certificate47
public import Certificates.Certificate48
public import Certificates.Certificate49
public import Certificates.Certificate50
public import Certificates.Certificate51
public import Certificates.Certificate52
public import Certificates.Certificate53
public import Certificates.Certificate54
public import Certificates.Certificate55
public import Certificates.Certificate56
public import Certificates.Certificate57
public import Certificates.Certificate58
public import Certificates.Certificate59
public import Certificates.Certificate60
public import Certificates.Certificate61
public import Certificates.Certificate62
public import Certificates.Certificate63
public import Certificates.Certificate64
public import Certificates.Certificate65
public import Certificates.Certificate66
public import Certificates.Certificate67
public import Certificates.Certificate68
public import Certificates.Certificate69
public import Certificates.Certificate70
public import Certificates.Certificate71
public import Certificates.Certificate72
public import Certificates.Certificate73
public import Certificates.Certificate74
public import Certificates.Certificate75
public import Certificates.Certificate80
public import Certificates.Certificate81
public import Certificates.Certificate113
public import Certificates.Certificate114
public import Certificates.Certificate115
public import Certificates.Certificate116
public import Certificates.Certificate117
public import Certificates.Certificate120
public import Certificates.Certificate123
public import Certificates.Certificate2264
public import Certificates.Certificate2268
public import Certificates.Certificate3084
public import Certificates.Certificate3120
public import Certificates.Certificate4051
public import Certificates.Certificate4058
public import Certificates.Certificate4079
public import Certificates.Certificate8018
public import Certificates.Certificate8019
public import Certificates.Certificate8020
public import Certificates.Certificate8024
public import Certificates.Certificate8029
public import Certificates.Certificate8032
public import Certificates.Certificate8033
public import Certificates.Certificate4082
public import Certificates.Certificate4083
public import Certificates.Certificate4084
public import CFSG.LocalAnalysis.ComponentInitial.SylowPointRecovery
public import CFSG.Sporadic.Schreier.TitsOther

public section

namespace CFSG.QuasithinUnique.Vol2Native.A312L

structure A312Residual : Prop where
  l3odd : FamL3odd
  u3odd : FamU3odd
  m22 : FamM22
  m23 : FamM23
  m24 : FamM24
  j1 : FamJ1
  j2 : FamJ2
  j4 : FamJ4
  hs : FamHs
  he : FamHe
  ru : FamRu
  sl3odd : FamSl3odd
  hat7 : FamHat7
  hatM22 : FamHatM22

theorem a312Families_of_residual
    (hR : A312Residual) : A312Families where
  alt6 := alt6
  alt7 := alt7
  l2p := l2p
  l2psq := l2psq
  l3odd := hR.l3odd
  u3odd := hR.u3odd
  l2even := l2even
  l3even := l3even
  u3even := u3even
  sp4 := sp4
  g2 := g2
  d4 := d4
  f4 := f4
  sz := sz
  tits := tits
  l4 := l4
  l5 := l5
  m11 := m11
  m12 := m12
  m22 := hR.m22
  m23 := hR.m23
  m24 := hR.m24
  j1 := hR.j1
  j2 := hR.j2
  j4 := hR.j4
  hs := hR.hs
  he := hR.he
  ru := hR.ru
  sl3even := famSl3even_of_minus sl3evenMinus
  sl3odd := hR.sl3odd
  hat6 := hat6
  hat7 := hR.hat7
  hatM22 := hR.hatM22

theorem a312ListFactsCat_of_residual
    (hT : ThreeCoverFactCat) (hR : A312Residual) :
    A312ListFactsCat :=
  a312ListFactsCat_of_families hT (a312Families_of_residual hR)

end CFSG.QuasithinUnique.Vol2Native.A312L
