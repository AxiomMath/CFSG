module

public import CFSG.GF2Type.Aschbacher1976Full.HSDefs
public import CFSG.GF2Type.Aschbacher1976Full.WidthBasic
import CFSG.GF2Type.Aschbacher1976Full.WidthCore

namespace CFSG.GF2Type.Aschbacher1976Full.HS
open CFSG
open CFSG.GF2Type.CenterFour
open Subgroup
variable {G : Type} [Group G] [Finite G] {z : G} {Z : Subgroup G} {A : Subgroup G}

public theorem ZF_conj_eq (hD : Aschbacher1976Full.Width.Z4Data z 2 Z A) (hz : orderOf z = 2)
    (hF2 : IsPGroup 2 (Fz z)) (g : G) : ZF (g⁻¹ * z * g) = conjugate Z g := by
  have hZ : centerAt z = Z :=
    Subgroup.ext fun x => Aschbacher1976Full.Width.mem_centerAt_iff hD hz hF2
  show centerAt (g⁻¹ * z * g) = conjugate Z g
  rw [centerAt_conj z g, hZ]

end CFSG.GF2Type.Aschbacher1976Full.HS
