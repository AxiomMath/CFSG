module

public import CFSG.GH74.GLS.Basic
public import CFSG.Open.AschbacherComponentTypeTheorem5MilestoneDefs

namespace CFSG.GH74.GLS.PU3.Thm5
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem core_eq (D : Subgroup G) : CFSG.Open.aschbacherThm5Core D = pPrimeCoreOf 2 D := by
  unfold CFSG.Open.aschbacherThm5Core pPrimeCoreOf
  rw [oddCore_eq]

end CFSG.GH74.GLS.PU3.Thm5
