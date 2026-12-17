module

public import CFSG.ClassicalGroups.Orthogonal.Derived
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.LocalAnalysis.ComponentInitial.BinaryStabilizer
open QuadraticMap
open Module
open CFSG.ClassicalGroups.Orthogonal
variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

public theorem reflect_apply_eq_add_of_map_eq_one {Q : QuadraticForm (ZMod 2) W} {b : W} (hb : Q b = 1)
    (x : W) : reflect Q b x = x + polar Q x b • b := by
  rw [reflect_apply (by rw [hb]; exact one_ne_zero), hb, div_one, polar_comm, sub_eq_add_neg,
    ← neg_smul, ZMod.neg_eq_self_mod_two]

end CFSG.LocalAnalysis.ComponentInitial.BinaryStabilizer
