module

public import Certificates.Certificate38951

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.GF2Type.Widths1112

open CFSG.Blueprint CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CFSG.Sporadic.Co2.Native
  CFSG.GF2W1112 Matrix

theorem co2_cover {v : Vec22} (hv : v ≠ 0) (hq : q₀₂ v = 0) :
    v ∈ co2Orbit 0 ∨ v ∈ co2Orbit 1 ∨ v ∈ co2Orbit 2 :=
  Certificates.certificate38951.1 v hv hq

end CFSG.GF2Type.Widths1112
