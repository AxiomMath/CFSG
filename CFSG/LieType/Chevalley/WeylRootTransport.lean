module

public import CFSG.LieType.Chevalley.PinnedBridge
public import CFSG.LieType.Chevalley.Canonical
public import CFSG.LieType.Chevalley.BorelStructure
public import CFSG.LieType.Chevalley.RootOps.All
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public noncomputable section

namespace CFSG.LieType.Chevalley

open CFSG.Blueprint.Chevalley

variable {τ : Tag}

theorem weylElt_mul_pinnedX_mul_inv
    (R : Type) [CommRing R] (i : Fin τ.rank)
    {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    ∃ ε : R, ε * ε = 1 ∧ ∀ c : R,
      weylElt τ R i 1 * pinnedX τ R α c * (weylElt τ R i 1)⁻¹ =
        pinnedX τ R (reflect τ i α) (ε * c) := by
  set F := rootOperatorFamily τ
  have hα' : IsRoot τ (reflect τ i α) := IsRoot.reflect i hα
  set s := (F.pinnedFamilySign α : R) with hs
  set s' := (F.pinnedFamilySign (reflect τ i α) : R) with hs'
  set σ := (F.sign i ⟨α, hα⟩ : R) with hσ
  have h1 : s * s = 1 := F.pinnedFamilySign_mul_self R α
  have h2 : s' * s' = 1 := F.pinnedFamilySign_mul_self R (reflect τ i α)
  have h3 : σ * σ = 1 := F.sign_cast_mul_self (R := R) i ⟨α, hα⟩
  refine ⟨s' * σ * s, by linear_combination (σ * σ * s * s) * h2 + (s * s) * h3 + h1, fun c => ?_⟩
  have hsm : simple τ i • (⟨α, hα⟩ : Root τ) = ⟨reflect τ i α, hα'⟩ :=
    Subtype.ext (simple_smul i α)
  rw [F.pinnedX_eq_eltUnit R hα, F.weylElt_mul_eltUnit_mul_inv, F.pinnedX_eq_eltUnit R hα', hsm]
  congr 1
  linear_combination (-(σ * s * c)) * h2

theorem map_conj_weylElt_rootSubgroup
    (R : Type) [CommRing R] (i : Fin τ.rank)
    {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    (rootSubgroup τ R α).map (MulAut.conj (weylElt τ R i 1)).toMonoidHom =
      rootSubgroup τ R (reflect τ i α) := by
  obtain ⟨ε, hε, h⟩ := weylElt_mul_pinnedX_mul_inv R i hα
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨c, rfl⟩
    simp only [SetLike.mem_coe, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, h]
    exact Subgroup.subset_closure ⟨_, rfl⟩
  · refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨c, rfl⟩
    refine ⟨pinnedX τ R α (ε * c), Subgroup.subset_closure ⟨_, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, h, ← mul_assoc, hε, one_mul]

theorem map_conj_prod_weylElt_rootSubgroup
    (R : Type) [CommRing R] (ω : List (Fin τ.rank))
    {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    (rootSubgroup τ R α).map (MulAut.conj (ω.map fun i => weylElt τ R i 1).prod).toMonoidHom =
      rootSubgroup τ R ((coxeterSystem τ).wordProd ω • α) := by
  induction ω with
  | nil =>
    ext g
    simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, map_conj_mul, ih,
      map_conj_weylElt_rootSubgroup R i (IsRoot.smul hα _), (coxeterSystem τ).wordProd_cons,
      mul_smul, simple_smul]

theorem canonical_weyl_root_transport
    (τ : Tag) (R : Type) [CommRing R] :
    (∀ (w : WeylGroup τ) (S : Set (Fin τ.rank → ℤ)), (∀ α ∈ S, IsRoot τ α) →
      (rootSpan τ R S).map (MulAut.conj (canonicalRep (coxeterSystem τ) R w)).toMonoidHom =
        rootSpan τ R ((fun α => w • α) '' S)) ∧
    (∀ (w : WeylGroup τ) (α : Fin τ.rank → ℤ), IsRoot τ α →
      (rootSubgroup τ R α).map (MulAut.conj (canonicalRep (coxeterSystem τ) R w)).toMonoidHom =
        rootSubgroup τ R (w • α)) ∧
    ∀ w : WeylGroup τ, canonicalRep (coxeterSystem τ) R w ∈
      Subgroup.normalizer (torusGroup τ R : Set (Module.End R (RootModule τ R))ˣ) := by
  have hroot : ∀ (w : WeylGroup τ) (α : Fin τ.rank → ℤ), IsRoot τ α →
      (rootSubgroup τ R α).map (MulAut.conj (canonicalRep (coxeterSystem τ) R w)).toMonoidHom =
        rootSubgroup τ R (w • α) := fun w α hα => by
    obtain ⟨ω, hω, rfl⟩ := (coxeterSystem τ).exists_isReduced w
    rw [canonicalRep_wordProd hω]
    exact map_conj_prod_weylElt_rootSubgroup R ω hα
  refine ⟨fun w S hS => ?_, hroot, fun w => ?_⟩
  · simp only [rootSpan, Subgroup.map_iSup, iSup_image]
    exact iSup_congr fun α => iSup_congr fun hα => hroot w α (hS α hα)
  · refine (Subgroup.closure_le _).2 ?_ (canonicalRep_mem_closure (coxeterSystem τ) R w)
    rintro _ ⟨i, rfl⟩
    exact weylElt_mem_normalizer_torus τ R i 1

end CFSG.LieType.Chevalley

end

namespace CFSG.HardMathSupport.Lang.E6Descent.TwistedDiag
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
variable {Ω : Type} [Field Ω]

public theorem canonicalRep_mem_monomial (w : WeylGroup Tag.E6) :
    canonicalRep (coxeterSystem Tag.E6) Ω w ∈ monomialSubgroup Tag.E6 Ω :=
  Subgroup.mem_sup_right (canonicalRep_mem_closure _ _ w)

end CFSG.HardMathSupport.Lang.E6Descent.TwistedDiag

namespace CFSG.SeitzReduction.F4Pilot
open Subgroup
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem rootSubgroup_smul_le_of_canonicalRep_mem {M : Subgroup (ModGL τ K)} {w : WeylGroup τ}
    (hw : canonicalRep (coxeterSystem τ) K w ∈ M) {δ : Fin τ.rank → ℤ} (hδ : IsRoot τ δ)
    (hδM : rootSubgroup τ K δ ≤ M) : rootSubgroup τ K (w • δ) ≤ M := by
  rw [← (canonical_weyl_root_transport τ K).2.1 w δ hδ]
  rintro _ ⟨x, hx, rfl⟩
  exact mul_mem (mul_mem hw (hδM hx)) (inv_mem hw)

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.ComponentClassification.RankTwoExceptional
open Subgroup
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley (WeylGroup canonicalRep coxeterSystem simple torusGroup borelGroup)
variable {K : Type} [Field K]

public theorem _root_.CFSG.ClassicalInvolution.G2D4Models.g2_torusGroup_commute
    {h h' : ModGL .G2 K} (hh : h ∈ torusGroup .G2 K)
    (hh' : h' ∈ torusGroup .G2 K) : h * h' = h' * h :=
  LieType.Chevalley.mul_comm_of_mem_diagonalGroup
    (LieType.Chevalley.torusGroup_le_diagonalGroup hh)
    (LieType.Chevalley.torusGroup_le_diagonalGroup hh')

end CFSG.ComponentClassification.RankTwoExceptional

namespace CFSG.SeitzReduction
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
variable {τ : Tag} {K : Type} [Field K]

public theorem classListE8_weylElt_conj_pinnedX [CharP K 2] (i : Fin τ.rank)
    {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) (c : K) :
    weylElt τ K i 1 * pinnedX τ K α c * (weylElt τ K i 1)⁻¹ = pinnedX τ K (reflect τ i α) c := by
  obtain ⟨ε, hε, h⟩ := weylElt_mul_pinnedX_mul_inv K i hα
  have hε1 : ε = 1 := by
    have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
    have : (ε - 1) * (ε - 1) = 0 := by linear_combination hε + (1 - ε) * h2
    exact sub_eq_zero.1 (mul_self_eq_zero.1 this)
  rw [h, hε1, one_mul]

end CFSG.SeitzReduction
