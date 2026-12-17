module

public import CFSG.ClassicalInvolution.Asc77.HypOmegaDefs
public import CFSG.ClassicalInvolution.SmallCases.Hat2A7Witness
import CFSG.ClassicalInvolution.Asc77.ModOApi

namespace CFSG.ClassicalInvolution.A7Core
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Hat2A7
open CFSG.ClassicalInvolution.Asc77
open scoped commutatorElement
variable {F : Type} [Group F] [Finite F]

omit [Finite F] in
public theorem forall_comm_of_oddQuotAut_eq_one {K : Subgroup F} {g : F}
    (hg : g ∈ Subgroup.normalizer (K : Set F)) (h : oddQuotAut K (conjOn K g hg) = 1) :
    ∀ k ∈ K, ⁅g, k⁆ ∈ oddCoreOf K := by
  intro k hk
  have h1 : oddQuotAut K (conjOn K g hg) ((⟨k, hk⟩ : ↥K) : OddQuot K) =
      ((⟨k, hk⟩ : ↥K) : OddQuot K) := by
    rw [h]
    rfl
  rw [oddQuotAut_mk] at h1
  have h2 : conjOn K g hg ⟨k, hk⟩ * (⟨k, hk⟩ : ↥K)⁻¹ ∈ classicalInvolutionOddCore ↥K := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h1,
      mul_inv_cancel]
  have hmem : ⁅g, k⁆ ∈ K := by
    rw [commutatorElement_def]
    exact K.mul_mem ((Subgroup.mem_normalizer_iff.mp hg k).mp hk) (K.inv_mem hk)
  refine mem_oddCoreOf_iff.mpr ⟨hmem, ?_⟩
  convert h2 using 1
  apply Subtype.ext
  simp [conjOn_apply, commutatorElement_def]

end CFSG.ClassicalInvolution.A7Core
