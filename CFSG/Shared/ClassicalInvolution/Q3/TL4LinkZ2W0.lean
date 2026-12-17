module

public import CFSG.ClassicalInvolution.Q3.TL4LinkZ2L2Defs
public import CFSG.ClassicalInvolution.Q3.TL4LinkZ2W0

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.TL4
open CFSG.ClassicalInvolution.Q3.TL4.Z2W
variable {Y : Type} [Group Y]

public theorem innerModOdd_conj {Λ : Subgroup Y} {x : Y} (hx : InnerModOdd Λ x) (g : Y) :
    InnerModOdd (conjSub g Λ) (g * x * g⁻¹) := by
  obtain ⟨w, hw, hxw⟩ := hx
  exact ⟨g * w * g⁻¹, conj_mem_conjSub hw g, Z2W.actsLike_conj hxw g⟩

end CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3
open CFSG.ClassicalInvolution.Q3.TL4
open CFSG.ClassicalInvolution.Q3.TL4.Z2W
variable {Y : Type} [Group Y]

public theorem innerModOdd_of_actsTriv {Λ : Subgroup Y} {x : Y} (h : ActsTriv Λ x) :
    InnerModOdd Λ x :=
  ⟨1, Λ.one_mem, Z2W.actsTriv_iff.mp h⟩

end CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big
