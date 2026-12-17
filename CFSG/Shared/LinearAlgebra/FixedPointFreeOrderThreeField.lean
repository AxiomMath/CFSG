module

public import CFSG.LinearAlgebra.FixedPointFreeOrderThreeField
import Mathlib.FieldTheory.Finiteness

namespace CFSG.LocalAnalysis.GorensteinLyons.OrderThreeHermitian
open Module
open CFSG.LinearAlgebra

public theorem natCard_omegaField : Nat.card OmegaField = 4 := by
  have : Module.Finite (ZMod 2) OmegaField := (AdjoinRoot.powerBasis' omegaPoly_monic).finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_omegaField, Nat.card_zmod]
  norm_num

end CFSG.LocalAnalysis.GorensteinLyons.OrderThreeHermitian
