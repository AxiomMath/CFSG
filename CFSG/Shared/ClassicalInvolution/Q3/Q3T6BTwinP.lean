module

public import CFSG.ClassicalInvolution.Q3.Q3T6XQuot
import CFSG.ClassicalInvolution.Q3.Q3T6BTwinP

namespace CFSG.ClassicalInvolution.Q3.Q3T6X
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Uniform
open CFSG.ClassicalInvolution.Uniform.U4
open CFSG.ClassicalInvolution.Q3.Q3T6B
open scoped commutatorElement MatrixGroups
set_option linter.unusedSectionVars false
variable {F : Type} [Group F] [Finite F]

public theorem comm_mem_oddCoreOf_of_imgz {J : Subgroup F} {t : F} (hJ : Mem3 J t) {a b : F}
    (ha : a ∈ Cz t) (hb : b ∈ J)
    (h : ⁅piz t ⟨a, ha⟩, piz t ⟨b, hJ.le_centralizer hb⟩⁆ ∈ oddCoreOf (imgz t J)) :
    ⁅a, b⁆ ∈ oddCoreOf J := by
  have hOJ : oddCoreOf (imgz t J) = ⊥ := Mem3.oddCoreOf_eq_bot (Mem3.imgz hJ) (exAt_zb t)
  rw [hOJ, Subgroup.mem_bot] at h
  have h1 := Q3T6Y.commutator_mem_oddCoreOf_Cz ha (hJ.le_centralizer hb)
    (commutatorElement_eq_one_iff_mul_comm.mp h)
  have h2 : oddCoreOf J = oddCoreOf (Cz t) :=
    Uniform.oddCoreIn_eq_of_intrinsic hJ.member (hJ.intrinsic solvableType_three)
  rw [h2]
  exact h1

end CFSG.ClassicalInvolution.Q3.Q3T6X
