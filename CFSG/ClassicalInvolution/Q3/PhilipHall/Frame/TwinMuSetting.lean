module

public import CFSG.ClassicalInvolution.Asc77.AscMuTabBasic
public import CFSG.ClassicalInvolution.Asc77.AscMuTabHub
public import CFSG.ClassicalInvolution.AschTight.S19TStmt
public import CFSG.ClassicalInvolution.Q3.PhilipHall.QuaternionBridge.GoodLift
public import CFSG.Sporadic.Schreier.J4SSylowBase

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinMu

open CFSG CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Asc77.Thompson
  CFSG.ClassicalInvolution.Disconnected.AschTight CFSG.ClassicalInvolution.Q3
  CFSG.ClassicalInvolution.Asc77.Star3T CFSG.ClassicalInvolution.Disconnected
  CFSG.ClassicalInvolution.Q3.PhilipHall.QuaternionBridge
open CFSG.ClassicalInvolution.Asc77.MuTab (muTabElt muTabElt_mem)

section Alg

variable {G : Type} [Group G]

end Alg

section Setting

@[expose] def ThompsonWitness {G : Type} [Group G] (Ω : Set (Subgroup G)) (K K' : Subgroup G)
    (z u : G) (J : Subgroup G) : Prop :=
  ∃ (W' : Subgroup G) (_ : W' ∈ WSet Ω) (ρa ρb ρc : Rep Ω W') (w v : G),
    ρa.K = K ∧ ρb.K = K' ∧ ρc.K = J ∧ w ∈ K ⊓ W' ∧ v ∈ K' ⊓ W' ∧ w * w = z ∧ v * v = z ∧
      w * v = u

end Setting

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinMu
