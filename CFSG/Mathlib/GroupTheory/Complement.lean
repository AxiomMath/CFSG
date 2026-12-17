module

public import Mathlib.GroupTheory.Complement
public import Init.Core
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.FieldTheory.Normal.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Order.CompletePartialOrder

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.Complement`

Lemmas about notions from `Mathlib.GroupTheory.Complement` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_mul_eq_of_isComplement' {G : Type} [Group G] {H K : Subgroup G}
    (h : H.IsComplement' K) (g : G) : ∃ s ∈ H, ∃ t ∈ K, s * t = g := by
  obtain ⟨-, hsurj⟩ := h
  obtain ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, hst⟩ := hsurj g
  exact ⟨s, hs, t, ht, hst⟩

section

open scoped Pointwise
variable {L : Type*} [Group L] {H : Subgroup L} {E : Subgroup L}

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem index_eq_card_of_isComplement' (hHE : H.IsComplement' E) : H.index = Nat.card E :=
  hHE.symm.index_eq_card

end

section

universe u

theorem complement_normal_of_central_kernel
    {G : Type*} [Group G] (normalGroup complement : Subgroup G)
    (hcentral : normalGroup ≤ Subgroup.center G)
    (hcomplement : complement.IsComplement' normalGroup) : complement.Normal := by
  have hnormalizer : (⊤ : Subgroup G) ≤ Subgroup.normalizer (complement : Set G) := by
    rw [← hcomplement.sup_eq_top]
    apply sup_le Subgroup.le_normalizer
    exact hcentral.trans (Subgroup.center_le_normalizer _)
  exact Subgroup.normalizer_eq_top_iff.mp (top_le_iff.mp hnormalizer)

theorem complement_restriction {G : Type u} [Group G]
    (normalSubgroup complement overgroup : Subgroup G) [normalSubgroup.Normal]
    (hcomplement : normalSubgroup.IsComplement' complement) (hle : normalSubgroup ≤ overgroup) :
    (normalSubgroup.subgroupOf overgroup).IsComplement' (complement.subgroupOf overgroup) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · apply Subgroup.disjoint_def.mpr
    intro element hnormal hcomplementMem
    apply Subtype.ext
    exact Subgroup.disjoint_def.mp hcomplement.disjoint hnormal hcomplementMem
  · apply Set.eq_univ_of_forall
    intro element
    have hmem : (element : G) ∈ normalSubgroup ⊔ complement := by
      rw [hcomplement.sup_eq_top]
      exact Subgroup.mem_top _
    obtain ⟨first, hfirst, second, hsecond, heq⟩ := Subgroup.mem_sup_of_normal_left.mp hmem
    have hsecondOvergroup : second ∈ overgroup := by
      have hproduct := overgroup.mul_mem (overgroup.inv_mem (hle hfirst)) element.property
      rw [← heq, inv_mul_cancel_left] at hproduct
      exact hproduct
    exact Set.mem_mul.mpr ⟨⟨first, hle hfirst⟩, hfirst, ⟨second, hsecondOvergroup⟩,
      hsecond, Subtype.ext heq⟩

theorem exists_hom_of_isComplement' {X M : Type*} [Group X] [Group M] {Q H : Subgroup X}
    [Q.Normal] (hQH : Q.IsComplement' H) (ψ : Q →* M) (τ : H →* M)
    (hc : ∀ (x : H) (q : Q) (hq : (x : X) * q * (x : X)⁻¹ ∈ Q),
      τ x * ψ q * (τ x)⁻¹ = ψ ⟨(x : X) * q * (x : X)⁻¹, hq⟩) :
    ∃ φ : X →* M, (∀ q : Q, φ q = ψ q) ∧ ∀ x : H, φ x = τ x := by
  let e := SemidirectProduct.mulEquivSubgroup hQH
  refine ⟨(SemidirectProduct.lift ψ τ ?_).comp e.symm.toMonoidHom, ?_, ?_⟩
  · intro x
    ext q
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [hc x q (Subgroup.Normal.conj_mem (q : X) q.2 (x : X))]
    congr 1
  · intro q
    have h1 : e.symm (q : X) = SemidirectProduct.inl q := by
      rw [MulEquiv.symm_apply_eq]
      simp [e, SemidirectProduct.mulEquivSubgroup_apply]
    simp [h1]
  · intro x
    have h1 : e.symm (x : X) = SemidirectProduct.inr x := by
      rw [MulEquiv.symm_apply_eq]
      simp [e, SemidirectProduct.mulEquivSubgroup_apply]
    simp [h1]

open scoped BigOperators Pointwise commutatorElement in
theorem isComplement'_subgroupOf_of_disjoint_mul_eq_univ
    {G : Type u} [Group G]
    {K H R : Subgroup G}
    (hHK : H ≤ K)
    (hRK : R ≤ K)
    (hdisj : Disjoint H R)
    (hmul : ((K : Set G) = (H : Set G) * (R : Set G))) :
    (H.subgroupOf K).IsComplement' (R.subgroupOf K) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    intro x hxH hxR
    apply Subtype.ext
    exact Subgroup.disjoint_def.mp hdisj
      (by simpa [Subgroup.mem_subgroupOf] using hxH)
      (by simpa [Subgroup.mem_subgroupOf] using hxR)
  · rw [Set.eq_univ_iff_forall]
    intro x
    have hxprod : (x : G) ∈ (H : Set G) * (R : Set G) := by
      rw [← hmul]
      exact x.property
    rcases hxprod with ⟨h, hhH, r, hrR, hhr⟩
    refine ⟨⟨h, hHK hhH⟩, ?_, ⟨r, hRK hrR⟩, ?_, ?_⟩
    · simpa [Subgroup.mem_subgroupOf] using hhH
    · simpa [Subgroup.mem_subgroupOf] using hrR
    · apply Subtype.ext
      exact hhr

theorem quotient_mk_injective_on_complement_sec9
    {R : Type*} [Group R] {K N : Subgroup R} [N.Normal]
    (hcomp : K.IsComplement' N) {x y : K}
    (hxy : (QuotientGroup.mk' N (x : R) : R ⧸ N) =
      QuotientGroup.mk' N (y : R)) :
    x = y := by
    have hdiv : (x : R) * (y : R)⁻¹ ∈ N := by
      rw [← QuotientGroup.eq_one_iff (N := N)]
      simpa [map_mul, map_inv] using
        congrArg (fun q => q * (QuotientGroup.mk' N (y : R))⁻¹) hxy
    have hxyK : (x : R) * (y : R)⁻¹ ∈ K :=
      K.mul_mem x.property (K.inv_mem y.property)
    have htop : ((x : R) * (y : R)⁻¹ : R) = 1 :=
      Subgroup.disjoint_def.mp hcomp.disjoint hxyK hdiv
    exact Subtype.ext (mul_inv_eq_one.mp htop)

section

open Subgroup
variable {G : Type u} [Group G]

end

end

end CFSG
