module

public import Certificates.Data.Kernel.KDense.Planes
public import Mathlib.Algebra.Group.Nat.Defs
import CFSG.Certificates.Kernel.BenesSound

namespace CFSG.KC.KStep.MonoAux
open CFSG.KC
open CFSG.KC.KDense
open CFSG.KC.MonsterConv.Perm

public theorem plane_lt' (S b x : ℕ) : plane S b x < 2 ^ S := by
  change (x >>> (b * S)) &&& ones S < 2 ^ S
  rw [Benes.ones_eq]
  exact Benes.land_ones_lt _ _

end CFSG.KC.KStep.MonoAux
