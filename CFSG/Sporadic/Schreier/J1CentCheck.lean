module

public import CFSG.Sporadic.Schreier.J1CentData
public import Certificates.Data.CFSGNative.SporadicSchreier.MathieuOddCore
public meta import CFSG.Sporadic.Schreier.J1CentData
public meta import Certificates.Data.CFSGNative.SporadicSchreier.MathieuOddCore
public import Certificates.Certificate2163

public section

namespace CFSG.Sporadic.Schreier

open CFSG.Sporadic.Th.Native CFSG.Sporadic.Schreier.Native

theorem j1_D_subsets : ∀ b : Fin 5 → Bool, b ⟨0, by norm_num⟩ = true →
    ((List.range 60).countP fun k =>
      if h : j1DClasses.2.1[k]! < 5 then b ⟨j1DClasses.2.1[k]!, h⟩ else false) ∣ 60 →
    ((List.range 60).countP fun k =>
      if h : j1DClasses.2.1[k]! < 5 then b ⟨j1DClasses.2.1[k]!, h⟩ else false) = 1 ∨
    ((List.range 60).countP fun k =>
      if h : j1DClasses.2.1[k]! < 5 then b ⟨j1DClasses.2.1[k]!, h⟩ else false) = 60 :=
  Certificates.certificate2163.2.2.2.2.2.2

end CFSG.Sporadic.Schreier
