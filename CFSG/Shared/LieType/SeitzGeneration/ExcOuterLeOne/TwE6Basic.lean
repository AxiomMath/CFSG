module

public import CFSG.LieType.SeitzGeneration.ExcOuterLeOne.TwE6Basic
import CFSG.Mathlib.Algebra.Group.Defs

namespace CFSG.LieType.SeitzGeneration.ExcOuterLeOne.TwOvergroup
open CFSG.LieType.SeitzGeneration
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {K : Type} [Field K] [Finite K]

omit [Finite K] in
public theorem alp_N_mem {P : Subgroup ↥(adjointGroup Tag.E6 K)}
    (hab : xE6 (Pi.single 2 1) (1 : K) * xE6 (Pi.single 4 1) (1 : K) ∈ P)
    (hcd : xE6 (-Pi.single 2 1) (-1 : K) * xE6 (-Pi.single 4 1) (-1 : K) ∈ P) :
    CFSG.LieType.Steinberg.weylElement (xPar (rootOperatorFamily Tag.E6)) 2 (1 : Kˣ) *
      CFSG.LieType.Steinberg.weylElement (xPar (rootOperatorFamily Tag.E6)) 4 (1 : Kˣ) ∈ P := by
  have hbc : xE6 (Pi.single 4 1) (1 : K) * xE6 (-Pi.single 2 1) (-1 : K) =
      xE6 (-Pi.single 2 1) (-1 : K) * xE6 (Pi.single 4 1) (1 : K) :=
    (alp_commute (isRoot_single Tag.E6 4) alp_root_m2 alp_ne_4_m2
      alp_nr_4_m2 (1 : K) (-1 : K)).eq
  have hda : xE6 (-Pi.single 4 1) (-1 : K) * xE6 (Pi.single 2 1) (1 : K) =
      xE6 (Pi.single 2 1) (1 : K) * xE6 (-Pi.single 4 1) (-1 : K) :=
    (alp_commute alp_root_m4 (isRoot_single Tag.E6 2) alp_ne_m4_2
      alp_nr_m4_2 (-1 : K) (1 : K)).eq
  have hba : xE6 (Pi.single 4 1) (1 : K) * xE6 (Pi.single 2 1) (1 : K) =
      xE6 (Pi.single 2 1) (1 : K) * xE6 (Pi.single 4 1) (1 : K) :=
    (alp_commute (isRoot_single Tag.E6 2) (isRoot_single Tag.E6 4) alp_ne_2_4 alp_nr_2_4
      (1 : K) (1 : K)).eq.symm
  have e := alp_XYX hbc hda hba
  have e2 : CFSG.LieType.Steinberg.weylElement (xPar (rootOperatorFamily Tag.E6)) 2 (1 : Kˣ) *
      CFSG.LieType.Steinberg.weylElement (xPar (rootOperatorFamily Tag.E6)) 4 (1 : Kˣ) =
      (xE6 (Pi.single 2 1) (1 : K) * xE6 (-Pi.single 2 1) (-1 : K) * xE6 (Pi.single 2 1) (1 : K)) *
        (xE6 (Pi.single 4 1) (1 : K) * xE6 (-Pi.single 4 1) (-1 : K) *
          xE6 (Pi.single 4 1) (1 : K)) := by
    unfold CFSG.LieType.Steinberg.weylElement
    simp only [inv_one, Units.val_one]
  rw [e2, ← e]
  exact P.mul_mem (P.mul_mem hab hcd) hab

end CFSG.LieType.SeitzGeneration.ExcOuterLeOne.TwOvergroup
