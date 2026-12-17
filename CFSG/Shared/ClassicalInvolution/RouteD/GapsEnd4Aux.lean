module

public import CFSG.ClassicalInvolution.Generic.Induction
import CFSG.ClassicalInvolution.Generic.StepMember
import CFSG.ClassicalInvolution.RouteD.GapsEnd4Aux

namespace CFSG.ClassicalInvolution.RouteD.Gaps
open CFSG.Open
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.RouteD
open scoped MatrixGroups
variable {p : ℕ} {f : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem commute_of_conjSub_eq {L : Subgroup G} {w t : G} (h2 : (2 : GaloisField p f) ≠ 0)
    (hex : classicalInvolutionOddCore L = ⊥) (hL : IsClassicalMember p f L w)
    (ht : conjSub t L = L) : Commute t w := by
  have hcl : IsClassicalMember p f (conjSub t L) (t * w * t⁻¹) := hL.conj t
  rw [ht] at hcl
  have := unique_involution_of_isClassicalMember h2 hex hL hcl
  exact (mul_inv_eq_iff_eq_mul.mp this.symm : t * w = w * t)

end CFSG.ClassicalInvolution.RouteD.Gaps
