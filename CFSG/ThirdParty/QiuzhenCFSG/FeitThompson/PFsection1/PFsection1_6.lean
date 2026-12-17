module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_5
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.Quotient
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.QuotientGroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.Analysis.Complex.Norm
import CFSG.Mathlib.Analysis.InnerProductSpace.Rayleigh
import CFSG.Mathlib.Analysis.InnerProductSpace.Semisimple
import CFSG.Mathlib.LinearAlgebra.Semisimple

namespace CFSG
end CFSG
open CFSG
/-!
# Peterfalvi, Section 1, Proposition (1.6)

This file is the Lean target for `PFtest/Blueprint/section1/proposition_1_6.tex`.

Current scope discipline:

* Proposition (1.5) is imported from `PFtest`; all other imports are Mathlib.
* No Lean files outside `PFtest` are imported or read.
* This file currently records honest kernel-stability infrastructure for
  Proposition (1.6).
* Part (a) is exposed as the public theorem `proposition_1_6_a`.
* The current quotient part is only a private conditional helper: it assumes
  the quotient-side class functions and their pullback equations instead of
  constructing them from `A ≤ Ker θ`, so it is not counted as book-facing
  Proposition (1.6.b).
-/

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section1
universe u
universe v

/-! ## Basic notation for Proposition (1.6) -/

@[expose] public def subgroupInKernel' {G : Type*} [Group G]
    (phi : ClassFunction G) (A : Subgroup G) : Prop :=
  ∀ a : A, phi a = degree phi

@[expose] public def subgroupInRepresentationKernel
    {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) : Prop :=
  ∀ a : A, ρ (a : G) = 1


/-! ## Honest kernel-transport lemmas -/


public lemma subgroupInKernel'_of_eq
    {G : Type*} [Group G]
    {phi psi : ClassFunction G} {A : Subgroup G}
    (hEq : phi = psi) (hA : subgroupInKernel' phi A) :
    subgroupInKernel' psi A := by
  subst hEq
  exact hA


lemma subgroupInKernel'_smul
    {G : Type*} [Group G] (z : ℂ) (phi : ClassFunction G) (A : Subgroup G)
    (hA : subgroupInKernel' phi A) :
    subgroupInKernel' (z • phi) A := by
  intro a
  simp [degree, hA a]

lemma subgroupInKernel'_of_smul_ne_zero
    {G : Type*} [Group G] {z : ℂ} (hz : z ≠ 0)
    (phi : ClassFunction G) (A : Subgroup G)
    (hA : subgroupInKernel' (z • phi) A) :
    subgroupInKernel' phi A := by
  intro a
  have h := hA a
  have hmul : z * phi a = z * phi 1 := by
    simpa [degree] using h
  exact mul_left_cancel₀ hz hmul

lemma subgroupInKernel'_fintype_sum
    {G ι : Type*} [Group G] [Finite ι]
    (Phi : ι → ClassFunction G) (A : Subgroup G)
    (hA : ∀ i, subgroupInKernel' (Phi i) A) :
    subgroupInKernel' (fun g => ∑ i, Phi i g) A := by
  intro a
  calc
    (∑ i : ι, Phi i a) = ∑ i : ι, Phi i 1 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      simpa [degree] using hA i a
    _ = degree (fun g => ∑ i : ι, Phi i g) := by
      simp [degree]

public lemma subgroupInKernel'_subgroupRestriction_iff
    {G : Type*} [Group G] (H A : Subgroup G) (hAH : A ≤ H)
    (phi : ClassFunction G) :
    subgroupInKernel' (subgroupRestriction H phi) (A.subgroupOf H) ↔ subgroupInKernel' phi A := by
  constructor
  · intro h a
    have haH : a.1 ∈ H := hAH a.2
    have hs : (⟨a.1, haH⟩ : H) ∈ A.subgroupOf H := by
      rw [Subgroup.mem_subgroupOf]
      simp [a.2]
    have h' := h ⟨⟨a.1, haH⟩, hs⟩
    simp [subgroupRestriction, degree] at h' ⊢
    exact h'
  · intro h a
    simpa [subgroupRestriction, degree] using h ⟨a.1, a.2⟩

@[expose] public def quotientImageSubgroup
    {G : Type*} [Group G] (H A : Subgroup G) [A.Normal] :
    Subgroup (G ⧸ A) :=
  H.map (QuotientGroup.mk' A)

public instance quotientImageSubgroup_normal
    {G : Type*} [Group G] (H A : Subgroup G) [A.Normal] [H.Normal] :
    (quotientImageSubgroup H A).Normal := by
  dsimp [quotientImageSubgroup]
  infer_instance

lemma quotientImageSubgroup_mk_mem
    {G : Type*} [Group G] (H A : Subgroup G) [A.Normal]
    {g : G} (hg : g ∈ H) :
    (QuotientGroup.mk' A g : G ⧸ A) ∈ quotientImageSubgroup H A := by
  exact ⟨g, hg, rfl⟩

theorem quotientImageSubgroup_mk_mem_iff
    {G : Type*} [Group G] (H A : Subgroup G) [A.Normal]
    (hAH : A ≤ H) (g : G) :
    (QuotientGroup.mk' A g : G ⧸ A) ∈ quotientImageSubgroup H A ↔ g ∈ H := by
  constructor
  · rintro ⟨x, hxH, hxq⟩
    have hxdiv : x / g ∈ A := by
      exact (QuotientGroup.eq_iff_div_mem).mp hxq
    have hxgA : x * g⁻¹ ∈ A := by
      simpa [div_eq_mul_inv] using hxdiv
    have hxgH : x * g⁻¹ ∈ H := hAH hxgA
    have hg_inv : g⁻¹ ∈ H := by
      simpa [div_eq_mul_inv, mul_assoc] using H.mul_mem (H.inv_mem hxH) hxgH
    exact (Subgroup.inv_mem_iff H).mp hg_inv
  · intro hg
    exact quotientImageSubgroup_mk_mem H A hg

public lemma inducedClassFunction_supportedOnSubgroup
    {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [Finite H] [hH : H.Normal]
    (theta : ClassFunction H) :
    supportedOnSubgroup (inducedClassFunction H theta) H := by
  intro g hg
  exact inducedClassFunction_eq_zero_of_not_mem H theta hg

public lemma degree_conjugateOnNormal
    {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    (theta : ClassFunction H) (g : G) :
    degree (conjugateOnNormal H theta g) = degree theta := by
  unfold degree conjugateOnNormal
  exact congrArg theta (Subtype.ext (by simp))

theorem quotient_inducedCF_supported
    {G : Type*} [Group G] [Finite G]
    (H A : Subgroup G) [Finite H] [A.Normal] [H.Normal]
    (thetaQuot : ClassFunction (quotientImageSubgroup H A)) :
    supportedOnSubgroup
      (inducedCF (quotientImageSubgroup H A) thetaQuot)
      (quotientImageSubgroup H A) := by
  exact inducedClassFunction_supportedOnSubgroup
    (quotientImageSubgroup H A) thetaQuot

theorem quotient_lift_inducedCF_supported
    {G : Type*} [Group G] [Finite G]
    (H A : Subgroup G) [Finite H] [A.Normal] [H.Normal] (_hAH : A ≤ H)
    (theta : ClassFunction H) (chiQuot : ClassFunction (G ⧸ A))
    (hchiQuot :
      ∀ g : G, chiQuot (QuotientGroup.mk' A g) = inducedCF H theta g) :
    supportedOnSubgroup chiQuot (quotientImageSubgroup H A) := by
  intro q hq
  rcases QuotientGroup.mk'_surjective A q with ⟨g, rfl⟩
  have hgH : g ∉ H := by
    intro hg
    exact hq (quotientImageSubgroup_mk_mem H A hg)
  rw [hchiQuot g]
  exact inducedClassFunction_eq_zero_of_not_mem H theta hgH

lemma quotient_mk_fiber_nat_card
    {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (q : G ⧸ A) :
    Nat.card {x : G // ((x : G ⧸ A) = q)} = Nat.card A := by
  classical
  let : Fintype (G ⧸ A) := Fintype.ofFinite (G ⧸ A)
  calc
    Nat.card {x : G // ((x : G ⧸ A) = q)} =
        Nat.card (A × ({q} : Set (G ⧸ A))) := by
      exact Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet A ({q}))
    _ = Nat.card A := by
      simp

lemma quotient_sum_lift
    {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [A.Normal] (F : G ⧸ A → ℂ) :
    (∑ x : G, F ((x : G ⧸ A))) =
      (Nat.card A : ℂ) * (∑ q : G ⧸ A, F q) := by
  classical
  let : Fintype (G ⧸ A) := Fintype.ofFinite (G ⧸ A)
  let : Fintype G := Fintype.ofFinite G
  calc
    (∑ x : G, F ((x : G ⧸ A))) =
        ∑ q : G ⧸ A, ∑ x : {x : G // ((x : G ⧸ A) = q)},
          F ((x : G ⧸ A)) := by
      exact (Fintype.sum_fiberwise (g := fun x : G => (x : G ⧸ A))
        (f := fun x : G => F ((x : G ⧸ A)))).symm
    _ = ∑ q : G ⧸ A, ∑ _x : {x : G // ((x : G ⧸ A) = q)}, F q := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      refine Finset.sum_congr rfl ?_
      intro x hx
      simp [x.2]
    _ = ∑ q : G ⧸ A, (Nat.card A : ℂ) * F q := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      rw [← quotient_mk_fiber_nat_card A q]
      simp
    _ = (Nat.card A : ℂ) * (∑ q : G ⧸ A, F q) := by
      rw [Finset.mul_sum]

lemma quotientImageSubgroup_card
    {G : Type*} [Group G] [Finite G]
    (H A : Subgroup G) [Finite H] [A.Normal] (hAH : A ≤ H) :
    Nat.card H = Nat.card (quotientImageSubgroup H A) * Nat.card A := by
  classical
  let f : H →* G ⧸ A := (QuotientGroup.mk' A).comp H.subtype
  have hker : f.ker = A.subgroupOf H := by
    ext h
    change (((h : G) : G ⧸ A) = 1) ↔ (h : G) ∈ A
    exact QuotientGroup.eq_one_iff (N := A) (h : G)
  have hrange : f.range = quotientImageSubgroup H A := by
    ext q
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨(h : G), h.2, rfl⟩
    · rintro ⟨g, hgH, rfl⟩
      exact ⟨⟨g, hgH⟩, rfl⟩
  have hsubcard : Nat.card (A.subgroupOf H) = Nat.card A := by
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAH).toEquiv
  have hquotcard :
      Nat.card (H ⧸ A.subgroupOf H) = Nat.card (quotientImageSubgroup H A) := by
    calc
      Nat.card (H ⧸ A.subgroupOf H) = Nat.card (H ⧸ f.ker) := by
        rw [hker]
      _ = Nat.card f.range := by
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (φ := f)).toEquiv
      _ = Nat.card (quotientImageSubgroup H A) := by
        rw [hrange]
  calc
    Nat.card H = Nat.card (H ⧸ A.subgroupOf H) * Nat.card (A.subgroupOf H) := by
      exact Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf H)
    _ = Nat.card (quotientImageSubgroup H A) * Nat.card A := by
      rw [hquotcard, hsubcard]

public theorem inducedCF_principal_quotientImageSubgroup_mk
    {G : Type*} [Group G] [Finite G]
    (H A : Subgroup G) [Finite H] [A.Normal] (hAH : A ≤ H)
    (g : G) :
    inducedCF H (principalCharacter H) g =
      inducedCF (quotientImageSubgroup H A)
        (principalCharacter (quotientImageSubgroup H A))
        (QuotientGroup.mk' A g) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (G ⧸ A) := Fintype.ofFinite (G ⧸ A)
  let B : Subgroup (G ⧸ A) := quotientImageSubgroup H A
  let qg : G ⧸ A := QuotientGroup.mk' A g
  let F : G ⧸ A → ℂ := fun y =>
    if y * qg * y⁻¹ ∈ B then (1 : ℂ) else 0
  have hterm : ∀ x : G,
      (if hx : x * g * x⁻¹ ∈ H then
        principalCharacter H ⟨x * g * x⁻¹, hx⟩
      else
        0) = F (QuotientGroup.mk' A x) := by
    intro x
    have hmem :
        (QuotientGroup.mk' A x) * qg * (QuotientGroup.mk' A x)⁻¹ ∈ B ↔
          x * g * x⁻¹ ∈ H := by
      simpa [B, qg, quotientImageSubgroup] using
        (quotientImageSubgroup_mk_mem_iff H A hAH (x * g * x⁻¹))
    by_cases hx : x * g * x⁻¹ ∈ H
    · have hxq :
          (QuotientGroup.mk' A x) * qg * (QuotientGroup.mk' A x)⁻¹ ∈ B :=
        hmem.2 hx
      have hxq' : (x : G ⧸ A) * qg * (x : G ⧸ A)⁻¹ ∈ B := by
        simpa using hxq
      simp [principalCharacter, hx]
      change (1 : ℂ) =
        if (x : G ⧸ A) * qg * (x : G ⧸ A)⁻¹ ∈ B then 1 else 0
      simp [hxq']
    · have hxq :
          ¬ (QuotientGroup.mk' A x) * qg * (QuotientGroup.mk' A x)⁻¹ ∈ B :=
        mt hmem.1 hx
      have hxq' : ¬ (x : G ⧸ A) * qg * (x : G ⧸ A)⁻¹ ∈ B := by
        simpa using hxq
      simp [hx]
      change (0 : ℂ) =
        if (x : G ⧸ A) * qg * (x : G ⧸ A)⁻¹ ∈ B then 1 else 0
      simp [hxq']
  have hsum_lift :
      (∑ x : G,
        (if hx : x * g * x⁻¹ ∈ H then
          principalCharacter H ⟨x * g * x⁻¹, hx⟩
        else
          0)) =
        (Nat.card A : ℂ) * (∑ y : G ⧸ A, F y) := by
    calc
      (∑ x : G,
        (if hx : x * g * x⁻¹ ∈ H then
          principalCharacter H ⟨x * g * x⁻¹, hx⟩
        else
          0)) =
          ∑ x : G, F (QuotientGroup.mk' A x) := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            exact hterm x
      _ = (Nat.card A : ℂ) * (∑ y : G ⧸ A, F y) :=
            quotient_sum_lift A F
  have hsum_quot :
      (∑ y : G ⧸ A,
        (if hy : y * QuotientGroup.mk' A g * y⁻¹ ∈ quotientImageSubgroup H A then
          principalCharacter (quotientImageSubgroup H A)
            ⟨y * QuotientGroup.mk' A g * y⁻¹, hy⟩
        else
          0)) =
        ∑ y : G ⧸ A, F y := by
    refine Finset.sum_congr rfl ?_
    intro y _hy
    by_cases hyB : y * QuotientGroup.mk' A g * y⁻¹ ∈ quotientImageSubgroup H A
    · simp [F, B, qg]
      rfl
    · simp [F, B, qg]
      rfl
  have hcard : Nat.card H = Nat.card B * Nat.card A := by
    simpa [B] using quotientImageSubgroup_card H A hAH
  have hA_ne : (Nat.card A : ℂ) ≠ 0 := by
    exact_mod_cast
      (Nat.card_ne_zero.mpr ⟨⟨1, A.one_mem⟩, inferInstance⟩ : Nat.card A ≠ 0)
  have hB_ne : (Nat.card B : ℂ) ≠ 0 := by
    exact_mod_cast
      (Nat.card_ne_zero.mpr ⟨⟨1, B.one_mem⟩, inferInstance⟩ : Nat.card B ≠ 0)
  calc
    inducedCF H (principalCharacter H) g =
        (Nat.card H : ℂ)⁻¹ *
          (∑ x : G,
            (if hx : x * g * x⁻¹ ∈ H then
              principalCharacter H ⟨x * g * x⁻¹, hx⟩
            else
              0)) := by
          rfl
    _ = (Nat.card H : ℂ)⁻¹ *
          ((Nat.card A : ℂ) * (∑ y : G ⧸ A, F y)) := by
          rw [hsum_lift]
    _ = (Nat.card B : ℂ)⁻¹ * (∑ y : G ⧸ A, F y) := by
          have hcardC : (Nat.card H : ℂ) =
              (Nat.card B : ℂ) * (Nat.card A : ℂ) := by
            exact_mod_cast hcard
          rw [hcardC]
          field_simp [hA_ne, hB_ne]
    _ = inducedCF (quotientImageSubgroup H A)
          (principalCharacter (quotientImageSubgroup H A))
          (QuotientGroup.mk' A g) := by
          rw [inducedCF, inducedClassFunction, hsum_quot]

theorem quotient_inducedCF_formula_on_subgroup
    {G : Type*} [Group G] [Finite G]
    (H A : Subgroup G) [Finite H] [A.Normal] [H.Normal] (hAH : A ≤ H)
    (theta : ClassFunction H)
    (thetaQuot : ClassFunction (quotientImageSubgroup H A))
    (hthetaQuot :
      ∀ h : H,
        thetaQuot ⟨((h : G) : G ⧸ A), quotientImageSubgroup_mk_mem H A h.2⟩ =
          theta h)
    (h : H) :
    inducedCF (quotientImageSubgroup H A) thetaQuot ((h : G) : G ⧸ A) =
      inducedCF H theta h := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype (G ⧸ A) := Fintype.ofFinite (G ⧸ A)
  let B : Subgroup (G ⧸ A) := quotientImageSubgroup H A
  let hB : B := ⟨((h : G) : G ⧸ A), quotientImageSubgroup_mk_mem H A h.2⟩
  let F : G ⧸ A → ℂ := fun q =>
    thetaQuot ⟨q * ((h : G) : G ⧸ A) * q⁻¹,
      (show B.Normal from inferInstance).conj_mem hB.1 hB.2 q⟩
  have hterm : ∀ x : G,
      theta ⟨x * h.1 * x⁻¹, (show H.Normal from inferInstance).conj_mem h.1 h.2 x⟩ =
        F ((x : G ⧸ A)) := by
    intro x
    simpa [F, hB] using
      (hthetaQuot
        ⟨x * h.1 * x⁻¹, (show H.Normal from inferInstance).conj_mem h.1 h.2 x⟩).symm
  have hsumTheta :
      (∑ x : G, theta ⟨x * h.1 * x⁻¹,
        (show H.Normal from inferInstance).conj_mem h.1 h.2 x⟩) =
        ∑ x : G, F ((x : G ⧸ A)) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    exact hterm x
  have hsumLift :
      (∑ x : G, theta ⟨x * h.1 * x⁻¹,
        (show H.Normal from inferInstance).conj_mem h.1 h.2 x⟩) =
        (Nat.card A : ℂ) * (∑ q : G ⧸ A, F q) := by
    rw [hsumTheta]
    exact quotient_sum_lift A F
  have hcard : Nat.card H = Nat.card B * Nat.card A := by
    simpa [B] using quotientImageSubgroup_card H A hAH
  have hA_ne : (Nat.card A : ℂ) ≠ 0 := by
    exact_mod_cast
      (Nat.card_ne_zero.mpr ⟨⟨1, A.one_mem⟩, inferInstance⟩ : Nat.card A ≠ 0)
  have hB_ne : (Nat.card B : ℂ) ≠ 0 := by
    exact_mod_cast
      (Nat.card_ne_zero.mpr ⟨⟨1, B.one_mem⟩, inferInstance⟩ : Nat.card B ≠ 0)
  calc
    inducedCF (quotientImageSubgroup H A) thetaQuot ((h : G) : G ⧸ A) =
        (Nat.card B : ℂ)⁻¹ * (∑ q : G ⧸ A, F q) := by
      rw [inducedCF, inducedClassFunction_formula_on_subgroup B thetaQuot hB]
    _ = (Nat.card H : ℂ)⁻¹ *
          ((Nat.card A : ℂ) * (∑ q : G ⧸ A, F q)) := by
      have hcardC : (Nat.card H : ℂ) = (Nat.card B : ℂ) * (Nat.card A : ℂ) := by
        exact_mod_cast hcard
      rw [hcardC]
      field_simp [hA_ne, hB_ne]
    _ = (Nat.card H : ℂ)⁻¹ *
          (∑ x : G, theta ⟨x * h.1 * x⁻¹,
            (show H.Normal from inferInstance).conj_mem h.1 h.2 x⟩) := by
      rw [hsumLift]
    _ = inducedCF H theta h := by
      rw [inducedCF, inducedClassFunction_formula_on_subgroup H theta h]

public theorem subgroupInKernel'_character_of_subgroupInRepresentationKernel
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G)
    (hV : subgroupInRepresentationKernel ρ A) :
    subgroupInKernel' ρ.character A := by
  intro a
  rw [degree]
  change LinearMap.trace ℂ V (ρ (a : G)) = LinearMap.trace ℂ V (ρ (1 : G))
  rw [hV a]
  simp

public lemma complex_eq_one_of_pow_eq_one_of_one_le_re {z : ℂ} {n : ℕ}
    (hn : n ≠ 0) (hz : z ^ n = 1) (hre : 1 ≤ z.re) :
    z = 1 := by
  have hnorm : ‖z‖ = 1 := rootOfUnity_norm_eq_one hn hz
  have hre_le : z.re ≤ 1 := by
    simpa [hnorm] using Complex.re_le_norm z
  have hre_eq : z.re = 1 := le_antisymm hre_le hre
  have hnormSq : z.re * z.re + z.im * z.im = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hnorm] at h
    norm_num at h
    exact h
  have him_sq : z.im * z.im = 0 := by
    nlinarith
  have him : z.im = 0 := mul_self_eq_zero.mp him_sq
  exact Complex.ext (by simp [hre_eq]) (by simp [him])

public theorem subgroupInRepresentationKernel_of_subgroupInKernel'_character
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G)
    (hV : subgroupInKernel' ρ.character A) :
    subgroupInRepresentationKernel ρ A := by
  intro a
  have hn : orderOf (a : G) ≠ 0 := Nat.ne_of_gt (orderOf_pos (a : G))
  have hpow : (ρ (a : G)) ^ orderOf (a : G) = 1 := by
    rw [← MonoidHom.map_pow, pow_orderOf_eq_one, MonoidHom.map_one]
  have htrace : LinearMap.trace ℂ V (ρ (a : G)) = (Module.finrank ℂ V : ℂ) := by
    have hchar := hV a
    rw [degree] at hchar
    change ρ.character (a : G) = ρ.character (1 : G) at hchar
    simpa [Representation.character] using hchar
  have hρ : ρ (a : G) = 1 :=
    BenderGlauberman.finite_order_eq_one_of_trace_eq_finrank (ρ (a : G)) hn hpow htrace
  exact hρ

public theorem subgroupInKernel'_character_iff_subgroupInRepresentationKernel
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) :
    subgroupInKernel' ρ.character A ↔ subgroupInRepresentationKernel ρ A := by
  constructor
  · exact subgroupInRepresentationKernel_of_subgroupInKernel'_character ρ A
  · exact subgroupInKernel'_character_of_subgroupInRepresentationKernel ρ A

public lemma representation_character_eq_of_div_mem_kernel
    {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G)
    (hker : subgroupInRepresentationKernel ρ A)
    {x y : G} (hxy : x / y ∈ A) :
    ρ.character x = ρ.character y := by
  let a : A := ⟨x / y, hxy⟩
  have hx : x = (a : G) * y := by
    simp [a, div_eq_mul_inv, mul_assoc]
  have hρ : ρ x = ρ y := by
    rw [hx, map_mul, hker a]
    simp
  simp [Representation.character, hρ]


lemma inducedCF_eq_of_div_mem_kernel
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (hker : subgroupInRepresentationKernel thetaRep (A.subgroupOf H))
    {g₁ g₂ : G} (hdiv : g₁ / g₂ ∈ A) :
    inducedCF H thetaRep.character g₁ = inducedCF H thetaRep.character g₂ := by
  classical
  unfold inducedCF inducedClassFunction
  refine congrArg ((Nat.card H : ℂ)⁻¹ * ·) ?_
  refine Finset.sum_congr rfl ?_
  intro x _hx
  let d : G := x * (g₁ / g₂) * x⁻¹
  have hdA : d ∈ A := by
    dsimp [d]
    simpa using (show A.Normal from inferInstance).conj_mem (g₁ / g₂) hdiv x
  have hdH : d ∈ H := hAH hdA
  have hfactor : x * g₁ * x⁻¹ = d * (x * g₂ * x⁻¹) := by
    dsimp [d]
    rw [div_eq_mul_inv]
    group
  have hmem : x * g₁ * x⁻¹ ∈ H ↔ x * g₂ * x⁻¹ ∈ H := by
    constructor
    · intro hg₁
      have hdH_inv : d⁻¹ ∈ H := H.inv_mem hdH
      have hy : x * g₂ * x⁻¹ = d⁻¹ * (x * g₁ * x⁻¹) := by
        rw [hfactor]
        group
      rw [hy]
      exact H.mul_mem hdH_inv hg₁
    · intro hg₂
      rw [hfactor]
      exact H.mul_mem hdH hg₂
  by_cases hg₂ : x * g₂ * x⁻¹ ∈ H
  · have hg₁ : x * g₁ * x⁻¹ ∈ H := hmem.mpr hg₂
    have hdivH :
        (⟨x * g₁ * x⁻¹, hg₁⟩ / ⟨x * g₂ * x⁻¹, hg₂⟩ : H) ∈ A.subgroupOf H := by
      rw [Subgroup.mem_subgroupOf]
      change (x * g₁ * x⁻¹) / (x * g₂ * x⁻¹) ∈ A
      rw [hfactor]
      dsimp [d] at hdA ⊢
      simpa [div_eq_mul_inv, mul_assoc] using hdA
    have hchar :=
      representation_character_eq_of_div_mem_kernel thetaRep (A.subgroupOf H) hker hdivH
    simp [hg₁, hg₂, hchar]
  · have hg₁ : ¬ x * g₁ * x⁻¹ ∈ H := by
      intro hxg₁
      exact hg₂ (hmem.mp hxg₁)
    simp [hg₁, hg₂]

@[expose] public def conjugateOrbitSumRepresentation
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup G) [Finite H] [H.Normal]
    (thetaRep : Representation ℂ H V) :
    Representation ℂ H (conjugateOrbitIndex H thetaRep.character → V) := by
  classical
  let ι := conjugateOrbitIndex H thetaRep.character
  letI : Fintype ι := Fintype.ofFinite ι
  exact
    { toFun := fun h =>
        { toFun := fun x i => (conjugateOrbitRepresentation H thetaRep i) h (x i)
          map_add' := by
            intro x y
            ext i
            simp
          map_smul' := by
            intro c x
            ext i
            simp }
      map_one' := by
        ext x i
        simp
      map_mul' := by
        intro a b
        ext x i
        simp [MonoidHom.map_mul] }

public theorem character_conjugateOrbitSumRepresentation
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup G) [Finite H] [H.Normal]
    (thetaRep : Representation ℂ H V) :
    (conjugateOrbitSumRepresentation H thetaRep).character =
      fun h => ∑ i : conjugateOrbitIndex H thetaRep.character,
        conjugateOrbitConj H thetaRep.character i h := by
  classical
  funext h
  let ι := conjugateOrbitIndex H thetaRep.character
  let : Fintype ι := Fintype.ofFinite ι
  let κ := Module.Free.ChooseBasisIndex ℂ V
  let b : Module.Basis κ ℂ V := Module.Free.chooseBasis ℂ V
  let L : ι → V →ₗ[ℂ] V :=
    fun i => (conjugateOrbitRepresentation H thetaRep i) h
  let T : (ι → V) →ₗ[ℂ] (ι → V) :=
    (conjugateOrbitSumRepresentation H thetaRep) h
  have htrace :
      LinearMap.trace ℂ (ι → V) T =
        ∑ i : ι, LinearMap.trace ℂ V (L i) := by
    have htrace_perm :=
      Theory.Representation.trace_pi_map_perm (R := ℂ) (ι := ι) (κ := κ) b
        (fun i : ι => i) L T (by
          intro x i
          rfl)
    simpa using htrace_perm
  calc
    (conjugateOrbitSumRepresentation H thetaRep).character h =
        LinearMap.trace ℂ (ι → V) T := by
          rfl
    _ = ∑ i : ι, LinearMap.trace ℂ V (L i) := htrace
    _ = ∑ i : ι, (conjugateOrbitRepresentation H thetaRep i).character h := by
          rfl
    _ = ∑ i : ι, conjugateOrbitConj H thetaRep.character i h := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [conjugateOrbitConj_representationCharacter H thetaRep i]

theorem subgroupInRepresentationKernel_conjugateOrbitSumRepresentation_component
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Subgroup G) [Finite H] [H.Normal]
    (thetaRep : Representation ℂ H V)
    (A : Subgroup H) (i : conjugateOrbitIndex H thetaRep.character)
    (hker :
      subgroupInRepresentationKernel
        (conjugateOrbitSumRepresentation H thetaRep) A) :
    subgroupInRepresentationKernel (conjugateOrbitRepresentation H thetaRep i) A := by
  classical
  intro a
  let ι := conjugateOrbitIndex H thetaRep.character
  let : Fintype ι := Fintype.ofFinite ι
  have hsum := hker a
  ext v
  let x : ι → V := fun j => if j = i then v else 0
  have heval :=
    congrArg
      (fun T : (ι → V) →ₗ[ℂ] (ι → V) => T x i) hsum
  change ((conjugateOrbitRepresentation H thetaRep i) (a : H)) (x i) = x i at heval
  simpa [x] using heval

public lemma subgroupInKernel'_conjugateOnNormal
    {G : Type*} [Group G]
    (H A : Subgroup G) [hH : H.Normal] [hA : A.Normal] (hAH : A ≤ H)
    (theta : ClassFunction H)
    (hker : subgroupInKernel' theta (A.subgroupOf H)) (x : G) :
    subgroupInKernel' (conjugateOnNormal H theta x) (A.subgroupOf H) := by
  intro a
  have haA : (((a : A.subgroupOf H) : H) : G) ∈ A := by
    exact Subgroup.mem_subgroupOf.mp a.2
  have hxaA : x * (((a : A.subgroupOf H) : H) : G) * x⁻¹ ∈ A := by
    simpa using hA.conj_mem (((a : A.subgroupOf H) : H) : G) haA x
  have hxaH : x * (((a : A.subgroupOf H) : H) : G) * x⁻¹ ∈ H := hAH hxaA
  have hker' :
      theta ⟨x * (((a : A.subgroupOf H) : H) : G) * x⁻¹, hxaH⟩ =
        degree theta := by
    exact hker ⟨⟨x * (((a : A.subgroupOf H) : H) : G) * x⁻¹, hxaH⟩, by
      exact Subgroup.mem_subgroupOf.mpr hxaA⟩
  rw [degree_conjugateOnNormal H theta x]
  simpa [conjugateOnNormal] using hker'

lemma subgroupInKernel'_conjugateOrbitConj
    {G : Type*} [Group G]
    (H A : Subgroup G) [H.Normal] [A.Normal] (hAH : A ≤ H)
    (theta : ClassFunction H)
    (hker : subgroupInKernel' theta (A.subgroupOf H))
    (i : conjugateOrbitIndex H theta) :
    subgroupInKernel' (conjugateOrbitConj H theta i) (A.subgroupOf H) := by
  refine Quotient.inductionOn i ?_
  intro x
  exact subgroupInKernel'_conjugateOnNormal H A hAH theta hker x

public lemma eq_of_eqOn_subgroup_and_supportedOnSubgroup
    {G : Type*} [Group G]
    (H : Subgroup G) (phi psi : ClassFunction G)
    (hEq : subgroupRestriction H phi = subgroupRestriction H psi)
    (hphi : supportedOnSubgroup phi H)
    (hpsi : supportedOnSubgroup psi H) :
    phi = psi := by
  funext g
  by_cases hg : g ∈ H
  · exact congrArg (fun f => f ⟨g, hg⟩) hEq
  · rw [hphi g hg, hpsi g hg]

/-! ## Proposition (1.6): theorem-local nodes -/

lemma proposition_1_6_part_a_forward
    {G ι : Type*} [Group G] [Finite ι]
    (H A : Subgroup G) [Finite H] [A.Normal] (hAH : A ≤ H)
    (theta : ClassFunction H) (conjs : ι → ClassFunction H)
    (r : ℕ) (chi : ClassFunction G)
    (hres : subgroupRestriction H chi = fun h => (r : ℂ) * ∑ i : ι, conjs i h)
    (hconjKernel :
      subgroupInKernel' theta (A.subgroupOf H) →
        ∀ i : ι, subgroupInKernel' (conjs i) (A.subgroupOf H)) :
    subgroupInKernel' theta (A.subgroupOf H) → subgroupInKernel' chi A := by
  intro htheta
  have hconjs : ∀ i : ι, subgroupInKernel' (conjs i) (A.subgroupOf H) :=
    hconjKernel htheta
  have hsum :
      subgroupInKernel' (fun h : H => ∑ i : ι, conjs i h) (A.subgroupOf H) :=
    subgroupInKernel'_fintype_sum conjs (A.subgroupOf H) hconjs
  have hscaled :
      subgroupInKernel' (fun h : H => (r : ℂ) * ∑ i : ι, conjs i h) (A.subgroupOf H) :=
    subgroupInKernel'_smul (r : ℂ) (fun h : H => ∑ i : ι, conjs i h) (A.subgroupOf H) hsum
  have hresKer : subgroupInKernel' (subgroupRestriction H chi) (A.subgroupOf H) :=
    subgroupInKernel'_of_eq hres.symm hscaled
  exact (subgroupInKernel'_subgroupRestriction_iff H A hAH chi).mp hresKer



theorem proposition_1_6_a_forward_canonical
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V) :
    subgroupInKernel' thetaRep.character (A.subgroupOf H) →
      subgroupInKernel' (inducedCF H thetaRep.character) A := by
  classical
  let theta : ClassFunction H := thetaRep.character
  let : Fintype (conjugateOrbitIndex H theta) := Fintype.ofFinite _
  have hres :
      subgroupRestriction H (inducedCF H theta) =
        fun h =>
          (H.relIndex (inertiaSubgroup H theta) : ℂ) *
            ∑ i : conjugateOrbitIndex H theta, conjugateOrbitConj H theta i h := by
    dsimp [theta]
    exact proposition_1_5_a_orbit_relIndex_canonical H thetaRep
  have hconjKernel :
      subgroupInKernel' theta (A.subgroupOf H) →
        ∀ i : conjugateOrbitIndex H theta,
          subgroupInKernel' (conjugateOrbitConj H theta i) (A.subgroupOf H) := by
    intro htheta i
    exact subgroupInKernel'_conjugateOrbitConj H A hAH theta htheta i
  exact proposition_1_6_part_a_forward H A hAH theta
    (conjugateOrbitConj H theta)
    (H.relIndex (inertiaSubgroup H theta))
    (inducedCF H theta) hres hconjKernel

theorem proposition_1_6_a_reverse_canonical
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V) :
    subgroupInKernel' (inducedCF H thetaRep.character) A →
      subgroupInKernel' thetaRep.character (A.subgroupOf H) := by
  classical
  intro hind
  let theta : ClassFunction H := thetaRep.character
  let ι := conjugateOrbitIndex H theta
  let r : ℕ := H.relIndex (inertiaSubgroup H theta)
  let : Fintype ι := Fintype.ofFinite ι
  let sumConj : ClassFunction H :=
    fun h => ∑ i : ι, conjugateOrbitConj H theta i h
  have hres :
      subgroupRestriction H (inducedCF H theta) =
        fun h =>
          (r : ℂ) *
            ∑ i : ι, conjugateOrbitConj H theta i h := by
    dsimp [theta, r]
    exact proposition_1_5_a_orbit_relIndex_canonical H thetaRep
  have hresKer :
      subgroupInKernel' (subgroupRestriction H (inducedCF H theta)) (A.subgroupOf H) :=
    (subgroupInKernel'_subgroupRestriction_iff H A hAH (inducedCF H theta)).mpr hind
  have hscaled :
      subgroupInKernel' ((r : ℂ) • sumConj) (A.subgroupOf H) := by
    change subgroupInKernel'
      (fun h : H => (r : ℂ) * ∑ i : ι, conjugateOrbitConj H theta i h)
      (A.subgroupOf H)
    exact subgroupInKernel'_of_eq hres hresKer
  have hr_ne : (r : ℂ) ≠ 0 := by
    exact_mod_cast (relIndex_inertia_ne_zero H theta)
  have hsumKer : subgroupInKernel' sumConj (A.subgroupOf H) :=
    subgroupInKernel'_of_smul_ne_zero hr_ne sumConj (A.subgroupOf H) hscaled
  have hsumKer' :
      subgroupInKernel'
        (fun h => ∑ i : conjugateOrbitIndex H thetaRep.character,
          conjugateOrbitConj H thetaRep.character i h)
        (A.subgroupOf H) := by
    simpa [sumConj, theta] using hsumKer
  have hsumRepCharKer :
      subgroupInKernel' (conjugateOrbitSumRepresentation H thetaRep).character
        (A.subgroupOf H) := by
    exact subgroupInKernel'_of_eq
      (character_conjugateOrbitSumRepresentation H thetaRep).symm hsumKer'
  have hsumRepKer :
      subgroupInRepresentationKernel
        (conjugateOrbitSumRepresentation H thetaRep) (A.subgroupOf H) :=
    (subgroupInKernel'_character_iff_subgroupInRepresentationKernel
      (conjugateOrbitSumRepresentation H thetaRep) (A.subgroupOf H)).mp hsumRepCharKer
  let base : ι := conjugateOrbitFiber H theta 1
  have hbaseRepKer :
      subgroupInRepresentationKernel
        (conjugateOrbitRepresentation H thetaRep base) (A.subgroupOf H) :=
    subgroupInRepresentationKernel_conjugateOrbitSumRepresentation_component H thetaRep
      (A.subgroupOf H) base hsumRepKer
  have hbaseCharKer :
      subgroupInKernel' (conjugateOrbitRepresentation H thetaRep base).character
        (A.subgroupOf H) :=
    subgroupInKernel'_character_of_subgroupInRepresentationKernel
      (conjugateOrbitRepresentation H thetaRep base) (A.subgroupOf H) hbaseRepKer
  have hbaseConjKer :
      subgroupInKernel' (conjugateOrbitConj H theta base) (A.subgroupOf H) := by
    rw [conjugateOrbitConj_representationCharacter H thetaRep base]
    exact hbaseCharKer
  simpa [theta, base, conjugateOrbit_base_eq_theta H theta] using hbaseConjKer

public theorem proposition_1_6_a
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V) :
    subgroupInKernel' thetaRep.character (A.subgroupOf H) ↔
      subgroupInKernel' (inducedCF H thetaRep.character) A := by
  constructor
  · exact proposition_1_6_a_forward_canonical H A hAH thetaRep
  · exact proposition_1_6_a_reverse_canonical H A hAH thetaRep

theorem quotient_restriction_eq_of_induction_formula
    {G : Type*} [Group G] [Finite G]
    (H A : Subgroup G) [Finite H] [A.Normal] [H.Normal]
    (theta : ClassFunction H)
    (thetaQuot : ClassFunction (quotientImageSubgroup H A))
    (chiQuot : ClassFunction (G ⧸ A))
    (hchiQuot :
      ∀ g : G, chiQuot (QuotientGroup.mk' A g) = inducedCF H theta g)
    (hindQuotFormula :
      ∀ h : H,
        inducedCF (quotientImageSubgroup H A) thetaQuot
          (QuotientGroup.mk' A (h : G)) =
            inducedCF H theta h) :
    subgroupRestriction (quotientImageSubgroup H A) chiQuot =
      subgroupRestriction (quotientImageSubgroup H A)
        (inducedCF (quotientImageSubgroup H A) thetaQuot) := by
  funext b
  rcases b.2 with ⟨g, hgH, hgq⟩
  let h : H := ⟨g, hgH⟩
  have hb :
      b = ⟨QuotientGroup.mk' A g, quotientImageSubgroup_mk_mem H A hgH⟩ := by
    ext
    exact hgq.symm
  calc
    subgroupRestriction (quotientImageSubgroup H A) chiQuot b =
        chiQuot (QuotientGroup.mk' A g) := by
          rw [hb]
          rfl
    _ = inducedCF H theta h := by
          simpa [h] using hchiQuot g
    _ = inducedCF (quotientImageSubgroup H A) thetaQuot (QuotientGroup.mk' A g) := by
          exact (hindQuotFormula h).symm
    _ = subgroupRestriction (quotientImageSubgroup H A)
          (inducedCF (quotientImageSubgroup H A) thetaQuot) b := by
          rw [hb]
          rfl

theorem proposition_1_6_b_from_quotient_formula
    {G : Type*} [Group G] [Finite G]
    (H A : Subgroup G) [Finite H] [A.Normal] [H.Normal] (hAH : A ≤ H)
    (theta : ClassFunction H)
    (thetaQuot : ClassFunction (quotientImageSubgroup H A))
    (chiQuot : ClassFunction (G ⧸ A))
    (hchiQuot :
      ∀ g : G, chiQuot (QuotientGroup.mk' A g) = inducedCF H theta g)
    (hindQuotFormula :
      ∀ h : H,
        inducedCF (quotientImageSubgroup H A) thetaQuot
          (QuotientGroup.mk' A (h : G)) =
            inducedCF H theta h) :
    chiQuot = inducedCF (quotientImageSubgroup H A) thetaQuot := by
  apply eq_of_eqOn_subgroup_and_supportedOnSubgroup (quotientImageSubgroup H A)
  · exact quotient_restriction_eq_of_induction_formula H A theta
      thetaQuot chiQuot hchiQuot hindQuotFormula
  · exact quotient_lift_inducedCF_supported H A hAH theta chiQuot hchiQuot
  · exact quotient_inducedCF_supported H A thetaQuot

theorem proposition_1_6_b_conditional
    {G : Type*} [Group G] [Finite G]
    (H A : Subgroup G) [Finite H] [A.Normal] [H.Normal] (hAH : A ≤ H)
    (theta : ClassFunction H)
    (thetaQuot : ClassFunction (quotientImageSubgroup H A))
    (chiQuot : ClassFunction (G ⧸ A))
    (_hthetaKernel : subgroupInKernel' theta (A.subgroupOf H))
    (hthetaQuot :
      ∀ h : H, ∀ hmem : ((h : G) : G ⧸ A) ∈ quotientImageSubgroup H A,
        thetaQuot ⟨((h : G) : G ⧸ A), hmem⟩ =
          theta h)
    (hchiQuot :
      ∀ g : G, chiQuot (QuotientGroup.mk' A g) = inducedCF H theta g) :
    chiQuot = inducedCF (quotientImageSubgroup H A) thetaQuot := by
  have hthetaQuot' :
      ∀ h : H,
        thetaQuot ⟨((h : G) : G ⧸ A), quotientImageSubgroup_mk_mem H A h.2⟩ =
          theta h := by
    intro h
    exact hthetaQuot h (quotientImageSubgroup_mk_mem H A h.2)
  exact proposition_1_6_b_from_quotient_formula H A hAH theta thetaQuot chiQuot
    hchiQuot (quotient_inducedCF_formula_on_subgroup H A hAH theta thetaQuot hthetaQuot')

public lemma quotientImageSubgroup_exists_preimage
    {G : Type*} [Group G] (H A : Subgroup G) [A.Normal]
    (q : quotientImageSubgroup H A) :
    ∃ h : H, QuotientGroup.mk' A (h : G) = q.1 := by
  rcases q.2 with ⟨g, hgH, hgq⟩
  exact ⟨⟨g, hgH⟩, hgq⟩

@[expose] public noncomputable def quotientThetaCharacter
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [A.Normal]
    (thetaRep : Representation ℂ H V) :
    ClassFunction (quotientImageSubgroup H A) :=
  fun q =>
    thetaRep.character
      (Classical.choose (quotientImageSubgroup_exists_preimage H A q))

public theorem quotientThetaCharacter_mk
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [A.Normal]
    (thetaRep : Representation ℂ H V)
    (hker : subgroupInRepresentationKernel thetaRep (A.subgroupOf H))
    (h : H) (hmem : ((h : G) : G ⧸ A) ∈ quotientImageSubgroup H A) :
    quotientThetaCharacter H A thetaRep ⟨((h : G) : G ⧸ A), hmem⟩ =
      thetaRep.character h := by
  classical
  let q : quotientImageSubgroup H A := ⟨((h : G) : G ⧸ A), hmem⟩
  let c : H := Classical.choose (quotientImageSubgroup_exists_preimage H A q)
  have hcq :
      QuotientGroup.mk' A (c : G) = q.1 :=
    Classical.choose_spec (quotientImageSubgroup_exists_preimage H A q)
  have hc : ((c : G) : G ⧸ A) = ((h : G) : G ⧸ A) := by
    simpa [q] using hcq
  have hdivA : (c : G) / (h : G) ∈ A :=
    (QuotientGroup.eq_iff_div_mem).mp hc
  have hdivH : (c / h : H) ∈ A.subgroupOf H := by
    rw [Subgroup.mem_subgroupOf]
    exact hdivA
  change thetaRep.character c = thetaRep.character h
  exact representation_character_eq_of_div_mem_kernel thetaRep
    (A.subgroupOf H) hker hdivH

@[expose] public noncomputable def quotientInducedCF
    {G : Type*} [Group G] [Finite G]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal]
    (theta : ClassFunction H) :
    ClassFunction (G ⧸ A) :=
  fun q => inducedCF H theta (Classical.choose (QuotientGroup.mk'_surjective A q))

public theorem quotientInducedCF_mk
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (hker : subgroupInRepresentationKernel thetaRep (A.subgroupOf H))
    (g : G) :
    quotientInducedCF H A thetaRep.character (QuotientGroup.mk' A g) =
      inducedCF H thetaRep.character g := by
  classical
  let x : G := Classical.choose
    (QuotientGroup.mk'_surjective A (QuotientGroup.mk' A g))
  have hx : QuotientGroup.mk' A x = QuotientGroup.mk' A g :=
    Classical.choose_spec
      (QuotientGroup.mk'_surjective A (QuotientGroup.mk' A g))
  have hdiv : x / g ∈ A := (QuotientGroup.eq_iff_div_mem).mp hx
  exact inducedCF_eq_of_div_mem_kernel H A hAH thetaRep hker hdiv

@[expose] public noncomputable def quotientRepresentationOfKernelSubgroup
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) [A.Normal]
    (hker : subgroupInRepresentationKernel ρ A) :
    Representation ℂ (G ⧸ A) V :=
  QuotientGroup.lift A ρ (by
    intro g hg
    rw [MonoidHom.mem_ker]
    exact hker ⟨g, hg⟩)

public theorem quotientRepresentationOfKernelSubgroup_mk
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Subgroup G) [A.Normal]
    (hker : subgroupInRepresentationKernel ρ A) (g : G) :
    quotientRepresentationOfKernelSubgroup ρ A hker (QuotientGroup.mk' A g) = ρ g := by
  exact QuotientGroup.lift_mk' (N := A)
    (φ := ρ) (by
      intro x hx
      rw [MonoidHom.mem_ker]
      exact hker ⟨x, hx⟩) g

@[expose] public noncomputable def quotientThetaRepresentation
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [A.Normal]
    (thetaRep : Representation ℂ H V)
    (hker : subgroupInRepresentationKernel thetaRep (A.subgroupOf H)) :
    Representation ℂ (quotientImageSubgroup H A) V :=
  (quotientRepresentationOfKernelSubgroup thetaRep (A.subgroupOf H) hker).comp
    (quotientSubgroupRangeEquiv H A).symm.toMonoidHom

public theorem quotientThetaRepresentation_character_mk
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [A.Normal]
    (thetaRep : Representation ℂ H V)
    (hker : subgroupInRepresentationKernel thetaRep (A.subgroupOf H))
    (h : H) (hmem : ((h : G) : G ⧸ A) ∈ quotientImageSubgroup H A) :
    (quotientThetaRepresentation H A thetaRep hker).character
        ⟨((h : G) : G ⧸ A), hmem⟩ =
      thetaRep.character h := by
  classical
  let q : quotientImageSubgroup H A := ⟨((h : G) : G ⧸ A), hmem⟩
  have hq :
      q = quotientSubgroupRangeEquiv H A
        (QuotientGroup.mk' (A.subgroupOf H) h) := by
    ext
    simpa [q] using (quotientSubgroupRangeEquiv_apply_mk H A h).symm
  have happ :
      quotientThetaRepresentation H A thetaRep hker q = thetaRep h := by
    change
      quotientRepresentationOfKernelSubgroup thetaRep (A.subgroupOf H) hker
        ((quotientSubgroupRangeEquiv H A).symm q) = thetaRep h
    rw [hq]
    simpa using
      quotientRepresentationOfKernelSubgroup_mk thetaRep (A.subgroupOf H) hker h
  simpa [Representation.character] using congrArg (LinearMap.trace ℂ V) happ

public theorem quotientThetaRepresentation_character
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [A.Normal]
    (thetaRep : Representation ℂ H V)
    (hker : subgroupInRepresentationKernel thetaRep (A.subgroupOf H)) :
    (quotientThetaRepresentation H A thetaRep hker).character =
      quotientThetaCharacter H A thetaRep := by
  classical
  funext q
  rcases quotientImageSubgroup_exists_preimage H A q with ⟨h, hq⟩
  have hq' : q = ⟨((h : G) : G ⧸ A), by
      simpa using quotientImageSubgroup_mk_mem H A h.2⟩ := by
    ext
    exact hq.symm
  rw [hq']
  calc
    (quotientThetaRepresentation H A thetaRep hker).character
        ⟨((h : G) : G ⧸ A), by simpa using quotientImageSubgroup_mk_mem H A h.2⟩ =
        thetaRep.character h := by
          exact quotientThetaRepresentation_character_mk H A thetaRep hker h
            (by simpa using quotientImageSubgroup_mk_mem H A h.2)
    _ = quotientThetaCharacter H A thetaRep
        ⟨((h : G) : G ⧸ A), by simpa using quotientImageSubgroup_mk_mem H A h.2⟩ := by
          exact (quotientThetaCharacter_mk H A thetaRep hker h
            (by simpa using quotientImageSubgroup_mk_mem H A h.2)).symm

public theorem inducedRepresentation_subgroupInRepresentationKernel
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (hthetaKernel : subgroupInKernel' thetaRep.character (A.subgroupOf H)) :
    subgroupInRepresentationKernel (Representation.ind H.subtype thetaRep) A := by
  have hindKernelCF :
      subgroupInKernel' (inducedCF H thetaRep.character) A :=
    (proposition_1_6_a H A hAH thetaRep).mp hthetaKernel
  have hindKernelChar :
      subgroupInKernel' (Representation.ind H.subtype thetaRep).character A :=
    subgroupInKernel'_of_eq
      (inducedCF_eq_representation_character_pf15 H thetaRep) hindKernelCF
  exact (subgroupInKernel'_character_iff_subgroupInRepresentationKernel
    (Representation.ind H.subtype thetaRep) A).mp hindKernelChar

@[expose] public noncomputable def quotientInducedRepresentation
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (hthetaKernel : subgroupInKernel' thetaRep.character (A.subgroupOf H)) :
    Representation ℂ (G ⧸ A) (Representation.IndV H.subtype thetaRep) :=
  quotientRepresentationOfKernelSubgroup
    (Representation.ind H.subtype thetaRep) A
    (inducedRepresentation_subgroupInRepresentationKernel H A hAH thetaRep hthetaKernel)

public theorem quotientInducedRepresentation_mk
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (hthetaKernel : subgroupInKernel' thetaRep.character (A.subgroupOf H))
    (g : G) :
    quotientInducedRepresentation H A hAH thetaRep hthetaKernel (QuotientGroup.mk' A g) =
      (Representation.ind H.subtype thetaRep) g :=
  quotientRepresentationOfKernelSubgroup_mk
    (Representation.ind H.subtype thetaRep) A
    (inducedRepresentation_subgroupInRepresentationKernel H A hAH thetaRep hthetaKernel) g

public theorem quotientInducedRepresentation_character_mk
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (hthetaKernel : subgroupInKernel' thetaRep.character (A.subgroupOf H))
    (g : G) :
    (quotientInducedRepresentation H A hAH thetaRep hthetaKernel).character
        (QuotientGroup.mk' A g) =
      inducedCF H thetaRep.character g := by
  classical
  have happ :=
    quotientInducedRepresentation_mk H A hAH thetaRep hthetaKernel g
  simpa [Representation.character, inducedCF_eq_representation_character_pf15 H thetaRep]
    using congrArg (LinearMap.trace ℂ (Representation.IndV H.subtype thetaRep)) happ

public theorem quotientInducedRepresentation_character
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (hthetaKernel : subgroupInKernel' thetaRep.character (A.subgroupOf H)) :
    (quotientInducedRepresentation H A hAH thetaRep hthetaKernel).character =
      quotientInducedCF H A thetaRep.character := by
  classical
  funext q
  rcases QuotientGroup.mk'_surjective A q with ⟨g, rfl⟩
  rw [quotientInducedRepresentation_character_mk H A hAH thetaRep hthetaKernel g]
  exact (quotientInducedCF_mk H A hAH thetaRep
    ((subgroupInKernel'_character_iff_subgroupInRepresentationKernel
      thetaRep (A.subgroupOf H)).mp hthetaKernel) g).symm

public theorem proposition_1_6_b_classFunction
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (hthetaKernel : subgroupInKernel' thetaRep.character (A.subgroupOf H)) :
    quotientInducedCF H A thetaRep.character =
      inducedCF (quotientImageSubgroup H A) (quotientThetaCharacter H A thetaRep) := by
  classical
  have hkerRep :
      subgroupInRepresentationKernel thetaRep (A.subgroupOf H) :=
    (subgroupInKernel'_character_iff_subgroupInRepresentationKernel
      thetaRep (A.subgroupOf H)).mp hthetaKernel
  exact proposition_1_6_b_conditional H A hAH thetaRep.character
    (quotientThetaCharacter H A thetaRep)
    (quotientInducedCF H A thetaRep.character)
    hthetaKernel
    (by
      intro h hmem
      exact quotientThetaCharacter_mk H A thetaRep hkerRep h hmem)
    (by
      intro g
      exact quotientInducedCF_mk H A hAH thetaRep hkerRep g)

public theorem proposition_1_6_b
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (htheta_irreducible : Representation.IsIrreducible thetaRep)
    (hthetaKernel : subgroupInKernel' thetaRep.character (A.subgroupOf H)) :
    (quotientInducedRepresentation H A hAH thetaRep hthetaKernel).character =
      (Representation.ind (quotientImageSubgroup H A).subtype
        (quotientThetaRepresentation H A thetaRep
          ((subgroupInKernel'_character_iff_subgroupInRepresentationKernel
            thetaRep (A.subgroupOf H)).mp hthetaKernel))).character := by
  classical
  have _hthetaIrr : Representation.IsIrreducible thetaRep := htheta_irreducible
  have hkerRep :
      subgroupInRepresentationKernel thetaRep (A.subgroupOf H) :=
    (subgroupInKernel'_character_iff_subgroupInRepresentationKernel
      thetaRep (A.subgroupOf H)).mp hthetaKernel
  calc
    (quotientInducedRepresentation H A hAH thetaRep hthetaKernel).character =
        quotientInducedCF H A thetaRep.character := by
          exact quotientInducedRepresentation_character H A hAH thetaRep hthetaKernel
    _ = inducedCF (quotientImageSubgroup H A) (quotientThetaCharacter H A thetaRep) := by
          exact proposition_1_6_b_classFunction H A hAH thetaRep hthetaKernel
    _ =
        (Representation.ind (quotientImageSubgroup H A).subtype
          (quotientThetaRepresentation H A thetaRep hkerRep)).character := by
          rw [← quotientThetaRepresentation_character H A thetaRep hkerRep]
          exact inducedCF_eq_representation_character_pf15
            (quotientImageSubgroup H A)
            (quotientThetaRepresentation H A thetaRep hkerRep)

end CFSG.Section1

end

namespace CFSG.LocalAnalysis.EvenBN.TwoF4
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem mem_of_mem_sup_of_pow_two_eq_one {Y H : Subgroup X} (hHY : H ≤ normalizer (Y : Set X))
    (hH : Odd (Nat.card H)) {g : X} (hg : g ∈ Y ⊔ H) {k : ℕ} (hgk : g ^ 2 ^ k = 1) : g ∈ Y := by
  rw [← SetLike.mem_coe, coe_mul_of_right_le_normalizer_left Y H hHY, Set.mem_mul] at hg
  obtain ⟨y, hy, c, hc, rfl⟩ := hg
  obtain ⟨y', hy', e⟩ := exists_pow_eq_mul_pow (hHY hc) hy (2 ^ k)
  rw [hgk] at e
  have hcY : c ^ 2 ^ k ∈ Y := by
    have : c ^ 2 ^ k = y'⁻¹ := by rw [← mul_left_cancel_iff (a := y'), ← e, mul_inv_cancel]
    rw [this]
    exact inv_mem hy'
  have hcop : (2 ^ k).Coprime (orderOf c) := by
    have h1 : orderOf c ∣ Nat.card H := by
      have := orderOf_dvd_natCard (⟨c, hc⟩ : H)
      rwa [Subgroup.orderOf_mk] at this
    exact Nat.Coprime.coprime_dvd_right h1 (Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hH))
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  have hcY' : c ∈ Y := hm ▸ pow_mem hcY m
  exact mul_mem hy hcY'

end CFSG.LocalAnalysis.EvenBN.TwoF4

namespace CFSG.Section13
universe u

public theorem theorem_13_5_subgroupInKernel_conjugateOrbitConj_iff
    {K : Type u}
    [Group K]
    (H A : Subgroup K)
    [hH : H.Normal]
    [hA : A.Normal]
    (hAH : A ≤ H)
    (theta : Section1.ClassFunction H)
    (i : Section1.conjugateOrbitIndex H theta) :
    Section1.subgroupInKernel'
        (Section1.conjugateOrbitConj H theta i) (A.subgroupOf H) ↔
      Section1.subgroupInKernel' theta (A.subgroupOf H) := by
  have hconjugate_iff : ∀ x : K,
      Section1.subgroupInKernel'
          (Section1.conjugateOnNormal H theta x) (A.subgroupOf H) ↔
        Section1.subgroupInKernel' theta (A.subgroupOf H) := by
    intro x
    constructor
    · intro hker a
      have hmemA : x⁻¹ * (((a : A.subgroupOf H) : H) : K) * x ∈ A := by
        simpa using hA.conj_mem (((a : A.subgroupOf H) : H) : K)
          (Subgroup.mem_subgroupOf.mp a.property) x⁻¹
      have hmemH : x⁻¹ * (((a : A.subgroupOf H) : H) : K) * x ∈ H := hAH hmemA
      have hker' :=
        hker ⟨⟨x⁻¹ * (((a : A.subgroupOf H) : H) : K) * x, hmemH⟩,
          Subgroup.mem_subgroupOf.mpr hmemA⟩
      have hdegree :
          Section1.degree (Section1.conjugateOnNormal H theta x) =
            Section1.degree theta := by
        unfold Section1.conjugateOnNormal Section1.degree
        exact congrArg theta (Subtype.ext (by simp))
      rw [hdegree] at hker'
      simpa [Section1.conjugateOnNormal, mul_assoc] using hker'
    · intro hker a
      have hmemA : x * (((a : A.subgroupOf H) : H) : K) * x⁻¹ ∈ A := by
        simpa using hA.conj_mem (((a : A.subgroupOf H) : H) : K)
          (Subgroup.mem_subgroupOf.mp a.property) x
      have hmemH : x * (((a : A.subgroupOf H) : H) : K) * x⁻¹ ∈ H := hAH hmemA
      have hker' :=
        hker ⟨⟨x * (((a : A.subgroupOf H) : H) : K) * x⁻¹, hmemH⟩,
          Subgroup.mem_subgroupOf.mpr hmemA⟩
      have hdegree :
          Section1.degree (Section1.conjugateOnNormal H theta x) =
            Section1.degree theta := by
        unfold Section1.conjugateOnNormal Section1.degree
        exact congrArg theta (Subtype.ext (by simp))
      rw [hdegree]
      simpa [Section1.conjugateOnNormal] using hker'
  refine Quotient.inductionOn i ?_
  intro x
  exact hconjugate_iff x

end CFSG.Section13

namespace CFSG.Section9
universe u

public theorem quotientInflatedCharacter_subgroupInKernel_sec9
    {L : Type u} [Group L] [Finite L]
    {H Z : Subgroup L} [Z.Normal]
    (θbar : Section1.ClassFunction (H.map (QuotientGroup.mk' Z))) :
    Section1.subgroupInKernel'
      (fun h : H => θbar (((QuotientGroup.mk' Z).subgroupMap H) h))
      (Z.subgroupOf H) := by
  classical
  intro z
  let qH : H →* H.map (QuotientGroup.mk' Z) := (QuotientGroup.mk' Z).subgroupMap H
  have hzq : qH z = 1 := by
    apply Subtype.ext
    change QuotientGroup.mk' Z ((z : H) : L) = 1
    exact (QuotientGroup.eq_one_iff (N := Z) (x := ((z : H) : L))).2 z.2
  change θbar (qH z) = θbar (qH 1)
  rw [hzq]
  rfl

end CFSG.Section9

namespace CFSG.Section1
universe u

public theorem isVirtualCharacter_isClassFunction
    {G : Type u} [Group G] [Finite G]
    {χ : ClassFunction G}
    (hχ : Theory.Character.IsVirtualCharacter χ) :
    IsClassFunction χ := by
  classical
  rcases hχ with ⟨r, m, n, ρ, rfl⟩
  intro x g
  unfold Theory.Character.virtualCharacterOfRepresentations
  refine Finset.sum_congr rfl ?_
  intro i _hi
  have hchar :
      (ρ i).character (x * g * x⁻¹) = (ρ i).character g := by
    simpa [mul_assoc] using Representation.char_conj (ρ := ρ i) g x
  simp [hchar]

end CFSG.Section1

namespace CFSG.BenderSuzuki.PFAppendixIV
open CFSG
open scoped IsMulCommutative
open Section1

public theorem subgroupInKernel'_sup_of_irreducible_appendixIV
    {L : Type*} [Group L] [Finite L]
    {A B : Subgroup L} {chi : ClassFunction L}
    (hirr : IsIrreducibleCharacterOnGroup chi)
    (hA : subgroupInKernel' chi A)
    (hB : subgroupInKernel' chi B) :
    subgroupInKernel' chi (A ⊔ B) := by
  rcases hirr with ⟨n, rho, hrho, hchi⟩
  have hAchar : subgroupInKernel' rho.character A :=
    subgroupInKernel'_of_eq hchi hA
  have hBchar : subgroupInKernel' rho.character B :=
    subgroupInKernel'_of_eq hchi hB
  have hArep : subgroupInRepresentationKernel rho A :=
    (subgroupInKernel'_character_iff_subgroupInRepresentationKernel rho A).mp hAchar
  have hBrep : subgroupInRepresentationKernel rho B :=
    (subgroupInKernel'_character_iff_subgroupInRepresentationKernel rho B).mp hBchar
  have hAle : A ≤ rho.ker := by
    intro a ha
    exact hArep ⟨a, ha⟩
  have hBle : B ≤ rho.ker := by
    intro b hb
    exact hBrep ⟨b, hb⟩
  have hsupRep : subgroupInRepresentationKernel rho (A ⊔ B) := by
    intro x
    exact (sup_le hAle hBle) x.property
  have hsupChar : subgroupInKernel' rho.character (A ⊔ B) :=
    (subgroupInKernel'_character_iff_subgroupInRepresentationKernel
      rho (A ⊔ B)).mpr hsupRep
  exact subgroupInKernel'_of_eq hchi.symm hsupChar

end CFSG.BenderSuzuki.PFAppendixIV

namespace CFSG.Section9
universe u

public theorem subgroupInKernel'_sup_of_irreducible_sec9
    {L : Type u} [Group L] [Finite L]
    {θ : Section1.ClassFunction L} {A B : Subgroup L}
    (hθirr : Section1.IsIrreducibleCharacterOnGroup θ)
    (hA : Section1.subgroupInKernel' θ A)
    (hB : Section1.subgroupInKernel' θ B) :
    Section1.subgroupInKernel' θ (A ⊔ B) := by
  rcases hθirr with ⟨n, ρ, _hρirr, hθeq⟩
  subst θ
  have hAker : Section1.subgroupInRepresentationKernel ρ A :=
    (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel ρ A).mp hA
  have hBker : Section1.subgroupInRepresentationKernel ρ B :=
    (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel ρ B).mp hB
  let K : Subgroup L :=
    { carrier := {g | ρ g = 1}
      one_mem' := by simp
      mul_mem' := by
        intro x y hx hy
        change ρ (x * y) = 1
        rw [map_mul, hx, hy, one_mul]
      inv_mem' := by
        intro x hx
        change ρ x = 1 at hx
        change ρ (x⁻¹) = 1
        have hmul : ρ (x⁻¹) * ρ x = 1 := by
          rw [← map_mul]
          simp
        rw [hx] at hmul
        simpa using hmul }
  have hAK : A ≤ K := by
    intro x hx
    exact hAker ⟨x, hx⟩
  have hBK : B ≤ K := by
    intro x hx
    exact hBker ⟨x, hx⟩
  have hsupK : A ⊔ B ≤ K := sup_le hAK hBK
  apply (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel
    ρ (A ⊔ B)).mpr
  intro x
  exact hsupK x.property

end CFSG.Section9

namespace CFSG.Section9
universe u

public theorem quotientInducedCF_eq_of_inducedCF_eq_sec9
    {L : Type u} [Group L] [Finite L]
    {H Z : Subgroup L} [H.Normal] [Z.Normal]
    {θ η : Section1.ClassFunction H}
    (h : Section1.inducedCF H θ = Section1.inducedCF H η) :
    Section1.quotientInducedCF H Z θ = Section1.quotientInducedCF H Z η := by
  classical
  ext q
  simp [Section1.quotientInducedCF, h]

end CFSG.Section9
