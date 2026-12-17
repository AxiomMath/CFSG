module

public import CFSG.LieType.Steinberg.CentralExt.SpinPlusCenter
import CFSG.LieType.Universal.SpinOmega.Center

namespace CFSG.SeitzReduction.SymplecticPilot
open Subgroup
open CFSG.LieType.Universal
open CFSG.LieType.Universal.Spin
variable {K : Type} [Field K] [CharP K 2]

public theorem q2Omega_center_spinGroup_quadPlus_eq_bot {n : ℕ} (hn : 3 ≤ n) :
    center (spinGroup (quadPlus n K)) = ⊥ := by
  obtain ⟨-, h1, h2⟩ := spinToStatedProj_quadPlus (n := n) (K := K) hn
  rw [← h2, h1]
  exact CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed.comap_statedScalars_quadPlus_eq_bot hn
    CharTwo.two_eq_zero

end CFSG.SeitzReduction.SymplecticPilot

namespace CFSG.ComponentClassification.HarrisLit.T1.F3D4
open CFSG
open Subgroup
open CFSG.LieType.Universal.Spin
open CFSG.LieType.Steinberg.CentralExt
open scoped commutatorElement
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
public theorem spin_center_eq :
    center (spinGroup (quadPlus 4 K)) = SpinPlusClosed.scalarSpin 4 K :=
  (spinToStatedProj_quadPlus (K := K) (by norm_num)).2.2.symm.trans
    (spinToStatedProj_quadPlus (K := K) (by norm_num)).2.1

end CFSG.ComponentClassification.HarrisLit.T1.F3D4
