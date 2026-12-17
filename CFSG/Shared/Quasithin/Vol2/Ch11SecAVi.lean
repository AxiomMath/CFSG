module

public import CFSG.Quasithin.Background.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Quasithin.Vol2.Ch11SecAVi

namespace CFSG.Quasithin.Vol2.Ch11.SecB
open CFSG.Open
open CFSG.Quasithin.Vol2.Ch11.SecA
open scoped IsMulCommutative Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem autOn_pCoreOf_le (A V : Subgroup G) :
    autOn (pCoreOf 2 A) V ≤ pCoreOf 2 (autOn A V) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2
    (A4.autOn_mono (CFSG.LieType.BorelTits.pCoreOf_le 2 A)) ?_
    (B6.isPGroup_autOn (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 A) V)
  refine le_normalizer_of_forall_conj fun a ha x hx => ?_
  obtain ⟨y, hy, hyV, rfl⟩ := mem_autOn_iff.mp ha
  obtain ⟨z, hz, hzV, rfl⟩ := mem_autOn_iff.mp hx
  rw [conjV_conj]
  exact conjV_mem_autOn ((Subgroup.mem_normalizer_iff.mp
    (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 A hy) z).mp hz) _

end CFSG.Quasithin.Vol2.Ch11.SecB
