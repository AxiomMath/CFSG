module

public import CFSG.GH74.GLS.Stage2.Local.Defs
import CFSG.GH74.GLS.Stage2.Local.Bar
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87.P85
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Stage2.Local
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {z : G}

public theorem toBar_inj_on_pgroup {Q : Subgroup ↥(Cen z)} (hQ : IsPGroup 2 Q) {x y : ↥(Cen z)} (hx : x ∈ Q)
    (hy : y ∈ Q) (h : toBar z x = toBar z y) : x = y := by
  have hker : x⁻¹ * y ∈ (toBar z).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
  have := eq_one_of_pgroup_of_odd hQ (odd_card_ker_toBar z) (Q.mul_mem (Q.inv_mem hx) hy) hker
  rwa [inv_mul_eq_one] at this

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87.P85
