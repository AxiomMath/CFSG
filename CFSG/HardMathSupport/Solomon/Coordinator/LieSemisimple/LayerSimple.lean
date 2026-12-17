module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.LayerBridge
import CFSG.Shared.Open.Defs

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

open CFSG.Open

variable {S : Type*} [Group S]

theorem perfectInLayer_of_normal_quasisimple {β : MulAut S} {J : Subgroup S}
    (hJC : J ≤ fixSubgroup β) [(J.subgroupOf (fixSubgroup β)).Normal]
    (hJq : CFSG.IsQuasisimple J)
    (hsol : Group.IsSolvable (↥(fixSubgroup β) ⧸ J.subgroupOf (fixSubgroup β))) :
    PerfectInLayer β := fun _P hPC hP =>
  (perfect_le_of_solvable_quotient hJC hsol hPC hP).trans
    (le_sSup ⟨hJC, CFSG.Open.IsSubnormal.step hJC inferInstance (CFSG.Open.IsSubnormal.refl _),
      LocalAnalysis.GLTheoremA.T263.DX.open_of_native hJq⟩)

theorem perfectInLayer_of_isSimpleGroup (β : MulAut S) (hs : IsSimpleGroup (fixSubgroup β))
    (hnc : ∃ a b : fixSubgroup β, a * b ≠ b * a) : PerfectInLayer β := by
  have : ((fixSubgroup β).subgroupOf (fixSubgroup β)).Normal := by
    rw [Subgroup.subgroupOf_self]
    infer_instance
  have : Subsingleton (↥(fixSubgroup β) ⧸ (fixSubgroup β).subgroupOf (fixSubgroup β)) := by
    refine ⟨fun a b => ?_⟩
    induction a using QuotientGroup.induction_on with | H a => ?_
    induction b using QuotientGroup.induction_on with | H b => ?_
    exact QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (a⁻¹ * b).2)
  exact perfectInLayer_of_normal_quasisimple (J := fixSubgroup β) le_rfl
    (Quasithin.H13.S126T2.isQuasisimple_of_simple_nc hs hnc) inferInstance

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

end

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.D4ThreeAux
open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement

public theorem _root_.CFSG.HardMathSupport.Dickson.DefCharOuter.perfectInLayer_of_fix_eq_omega {S : Type*} [Group S] {β : MulAut S} {N J : Subgroup S}
    (hfix : fixSubgroup β = N) (hJN : J ≤ N) (hJn : (J.subgroupOf N).Normal)
    (hJq : CFSG.IsQuasisimple J) (hsol : Group.IsSolvable (↥N ⧸ J.subgroupOf N)) :
    PerfectInLayer β := by
  subst hfix
  have := hJn
  exact LieSemisimple.perfectInLayer_of_normal_quasisimple hJN hJq hsol

end CFSG.HardMathSupport.Dickson.DefCharOuter.D4ThreeAux
