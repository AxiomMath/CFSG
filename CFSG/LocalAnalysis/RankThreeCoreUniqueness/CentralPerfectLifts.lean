module

public import CFSG.Mathlib.GroupTheory.Basic
public import CFSG.Open.Defs
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple

public section

open CFSG.Open
open CFSG.Open
open scoped commutatorElement

namespace CFSG.RankThreeCoreUniqueness.Helpers

theorem commutator_sup_central_eq
    {G : Type*} [Group G] (normalGroup centralGroup : Subgroup G)
    (hnormal : normalGroup.Normal) (hcentral : centralGroup ≤ Subgroup.center G) :
    ⁅normalGroup ⊔ centralGroup, normalGroup ⊔ centralGroup⁆ =
      ⁅normalGroup, normalGroup⁆ := by
  let : normalGroup.Normal := hnormal
  apply le_antisymm _ (Subgroup.commutator_mono le_sup_left le_sup_left)
  apply Subgroup.commutator_le.mpr
  intro first hfirst second hsecond
  obtain ⟨firstNormal, hfirstNormal, firstCentral, hfirstCentral, rfl⟩ :=
    Subgroup.mem_sup_of_normal_left.mp hfirst
  obtain ⟨secondNormal, hsecondNormal, secondCentral, hsecondCentral, rfl⟩ :=
    Subgroup.mem_sup_of_normal_left.mp hsecond
  have hfirstZero : ⁅firstCentral, secondNormal * secondCentral⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (hcentral hfirstCentral) _).symm
  have hsecondZero : ⁅firstNormal, secondCentral⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp (hcentral hsecondCentral) _)
  rw [commutatorElement_mul_left_eq_conj_mul, hfirstZero,
    mul_one, mul_inv_cancel, one_mul,
    commutatorElement_mul_right_eq_mul_conj, hsecondZero]
  simpa only [mul_one, mul_inv_cancel_right] using
    Subgroup.commutator_mem_commutator hfirstNormal hsecondNormal

theorem central_extension_perfect_derived
    {G Image : Type*} [Group G] [Group Image] [Group.IsPerfect Image]
    (homomorphism : G →* Image) (hsurjective : Function.Surjective homomorphism)
    (hcentral : homomorphism.ker ≤ Subgroup.center G) :
    Group.IsPerfect (commutator G) := by
  apply Subgroup.isPerfect_iff.mpr
  have hequal := commutator_sup_central_eq (commutator G) homomorphism.ker inferInstance hcentral
  rw [central_lift_derived_sup_kernel homomorphism hsurjective,
    ← commutator_def] at hequal
  exact hequal.symm

theorem surjective_centerless_image_center_eq_kernel
    {G Image : Type*} [Group G] [Group Image]
    (homomorphism : G →* Image) (hsurjective : Function.Surjective homomorphism)
    (hcentral : homomorphism.ker ≤ Subgroup.center G)
    (hcenterless : Subgroup.center Image = ⊥) :
    Subgroup.center G = homomorphism.ker := by
  apply le_antisymm _ hcentral
  intro element helement
  have himageCenter : homomorphism element ∈ Subgroup.center Image := by
    apply Subgroup.mem_center_iff.mpr
    intro other
    obtain ⟨preimage, rfl⟩ := hsurjective other
    simpa only [map_mul] using congrArg homomorphism
      (Subgroup.mem_center_iff.mp helement preimage)
  exact Subgroup.mem_bot.mp (hcenterless ▸ himageCenter)

theorem perfect_central_extension_simple_image_quasisimple
    {G Image : Type*} [Group G] [Group Image] [Group.IsPerfect G] [IsSimpleGroup Image]
    (homomorphism : G →* Image) (hsurjective : Function.Surjective homomorphism)
    (hcentral : homomorphism.ker ≤ Subgroup.center G)
    (hnonab : ∃ first second : Image, first * second ≠ second * first) :
    IsQuasisimple G := by
  refine ⟨Group.IsPerfect.commutator_eq_top, ?_⟩
  have hcenter := surjective_centerless_image_center_eq_kernel homomorphism hsurjective hcentral
    (GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hnonab)
  let quotientEquiv :=
    (QuotientGroup.quotientMulEquivOfEq hcenter).trans
      (QuotientGroup.quotientKerEquivOfSurjective homomorphism hsurjective)
  exact quotientEquiv.isSimpleGroup

theorem central_extension_nonabelian_simple_derived_quasisimple
    {G Image : Type*} [Group G] [Group Image] [IsSimpleGroup Image]
    (homomorphism : G →* Image) (hsurjective : Function.Surjective homomorphism)
    (hcentral : homomorphism.ker ≤ Subgroup.center G)
    (hnonab : ∃ first second : Image, first * second ≠ second * first) :
    IsQuasisimple (commutator G) ∧
      Function.Surjective (homomorphism.comp (commutator G).subtype) := by
  let : Group.IsPerfect Image := Sporadic.Fi24I301Cover.isPerfect_of_isSimpleGroup hnonab
  let : Group.IsPerfect (commutator G) := central_extension_perfect_derived
    homomorphism hsurjective hcentral
  have hderivedSurjective := surjective_comp_commutator_subtype homomorphism hsurjective
  have hderivedCentral : (homomorphism.comp (commutator G).subtype).ker ≤
      Subgroup.center (commutator G) := by
    intro element helement
    apply Subgroup.mem_center_iff.mpr
    intro other
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (hcentral helement) other.val
  exact ⟨perfect_central_extension_simple_image_quasisimple _ hderivedSurjective
    hderivedCentral hnonab, hderivedSurjective⟩

end CFSG.RankThreeCoreUniqueness.Helpers
