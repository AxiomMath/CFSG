module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_6
import CFSG.Mathlib.Analysis.Complex.Norm
import CFSG.Mathlib.Analysis.InnerProductSpace.Rayleigh
import CFSG.Mathlib.Analysis.InnerProductSpace.Semisimple
import CFSG.Mathlib.LinearAlgebra.Semisimple

namespace CFSG
end CFSG
open CFSG

/-!
# Suzuki VI.1.8(ii)

An irreducible character takes its degree at exactly the elements in the
kernel of its representation.
-/

namespace CFSG.BenderSuzuki
namespace External
namespace Suzuki
namespace VI

universe u v

/-- Suzuki, *Group Theory II*, Chapter 6, (1.8)(ii). -/
public theorem suzuki_ch6_theorem_1_8_ii
    {G : Type u} [Group G] [Finite G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (x : G) :
    rho.character x = rho.character 1 ↔ x ∈ rho.ker := by
  constructor
  · intro hx
    rw [MonoidHom.mem_ker]
    apply BenderGlauberman.finite_order_eq_one_of_trace_eq_finrank (rho x)
    · exact Nat.ne_of_gt (orderOf_pos x)
    · rw [← MonoidHom.map_pow, pow_orderOf_eq_one, MonoidHom.map_one]
    · simpa [Representation.character] using hx
  · intro hx
    rw [MonoidHom.mem_ker] at hx
    simp [Representation.character, hx]

end VI
end Suzuki
end External
end CFSG.BenderSuzuki
