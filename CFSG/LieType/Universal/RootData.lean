module

public import CFSG.LieType.RootSystem.Cartan
public import CFSG.LieType.CurtisTits.Reduction

public section

namespace CFSG.LieType.Universal

open CFSG.LieType.RootSystem CFSG.LieType.CurtisTits

universe u w

structure UniversalRootDatum (K : Type u) [Group K] where
  rank : ℕ
  cartan : Matrix (Fin rank) (Fin rank) ℤ
  isFiniteType : TauCeti.IsFiniteType cartan
  divisible : Set (Fin rank)
  rootGroup : (Fin rank → ℤ) → Subgroup K

@[expose] def IsNegMultiple {ι : Type*} (α β : ι → ℤ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a • β = -(b • α)

namespace UniversalRootDatum

variable {K : Type u} [Group K] (D : UniversalRootDatum K)

abbrev roots : Set (Fin D.rank → ℤ) := RootSystem.roots D.isFiniteType D.divisible

@[expose] def cone (α β : Fin D.rank → ℤ) : Set (Fin D.rank → ℤ) :=
  {γ | γ ∈ D.roots ∧ ∃ a b : ℕ, γ = a • α + b • β}

@[expose] def relsR1 : Set (Set (Fin D.rank → ℤ)) :=
  {S | ∃ α ∈ D.roots, ∃ β ∈ D.roots, ¬ IsNegMultiple α β ∧ S = D.cone α β}

@[expose] def relsR2 : Set (Set (Fin D.rank → ℤ)) :=
  {S | ∃ i : Fin D.rank, S = {Pi.single i 1, -Pi.single i 1}}

abbrev levi (J : Finset (Fin D.rank)) : Subgroup K := CurtisTits.levi D.rootGroup J

abbrev leviAmalgam : {J : Finset (Fin D.rank) // J.card ≤ 2} → Subgroup K :=
  CurtisTits.leviAmalgam D.rootGroup

@[expose] def SteinbergPresentation : Prop :=
  (⨆ γ ∈ D.roots, D.rootGroup γ = ⊤) ∧
    IsPresentedBy.{u, w} D.roots D.rootGroup (D.relsR1 ∪ D.relsR2)

theorem rels_conj (S : Set (Fin D.rank → ℤ)) (hS : S ∈ D.relsR1 ∪ D.relsR2) :
    S ⊆ D.roots ∧ ∃ (u : (coxeterMatrix D.isFiniteType).Group) (J : Finset (Fin D.rank)),
      J.card ≤ 2 ∧ ∀ γ ∈ S, ∀ k ∉ J, weylAction D.isFiniteType u γ k = 0 := by
  rcases hS with ⟨α, hα, β, hβ, -, rfl⟩ | ⟨i, rfl⟩
  · refine ⟨fun γ hγ => hγ.1, ?_⟩
    obtain ⟨u, J, hJ, hu⟩ := exists_weylAction_support_subset D.isFiniteType D.divisible hα hβ
    refine ⟨u, J, hJ, fun γ hγ => hu γ hγ.1 ?_⟩
    obtain ⟨-, a, b, rfl⟩ := hγ
    exact ⟨a, b, fun k => by simp⟩
  · have hΦ := isCTRootSystem D.isFiniteType D.divisible
    have hneg : -Pi.single i 1 ∈ D.roots := by
      have := hΦ.smul_mem ((coxeterMatrix D.isFiniteType).toCoxeterSystem.simple i) _
        (hΦ.single_mem i)
      rwa [hΦ.simple_single] at this
    refine ⟨?_, 1, {i}, by simp, ?_⟩
    · rintro γ (rfl | rfl)
      exacts [hΦ.single_mem i, hneg]
    · rintro γ (rfl | rfl) k hk
      · simp [Pi.single_eq_of_ne (by simpa using hk : k ≠ i)]
      · simp [Pi.single_eq_of_ne (by simpa using hk : k ≠ i)]

theorem isUniversalCompletion_of_steinbergPresentation {n : Fin D.rank → K}
    {H : Fin D.rank → Subgroup K}
    (hK : IsCTGroupDatum (coxeterMatrix D.isFiniteType).toCoxeterSystem
      (weylAction D.isFiniteType) D.roots D.rootGroup n H)
    (hSt : SteinbergPresentation.{u, max w u} D) :
    IsUniversalCompletion.{u, 0, w} D.leviAmalgam :=
  isUniversalCompletion_levi (isCTRootSystem D.isFiniteType D.divisible) hK _ D.rels_conj hSt.2

end UniversalRootDatum

end CFSG.LieType.Universal

end

namespace CFSG.SeitzReduction.F4Pilot
open CFSG.LieType
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.LieType.CurtisTits
variable {G : Type*} [Group G] {D : UniversalRootDatum G}

public theorem neg_single_mem_roots (i : Fin D.rank) : -Pi.single i 1 ∈ D.roots := by
  have hΦ := isCTRootSystem D.isFiniteType D.divisible
  have h := hΦ.smul_mem ((coxeterMatrix D.isFiniteType).toCoxeterSystem.simple i) _
    (hΦ.single_mem i)
  rwa [hΦ.simple_single] at h

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.StandardType.RCKRP
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open CFSG.StandardType

public theorem irgT6_neg_mem_roots {K : Type*} [Group K] (D : UniversalRootDatum K)
    {γ : Fin D.rank → ℤ} (hγ : γ ∈ D.roots) : -γ ∈ D.roots := by
  simp only [UniversalRootDatum.roots, CFSG.LieType.RootSystem.roots, Set.mem_union,
    Set.mem_ofPred_eq] at hγ ⊢
  rcases hγ with ⟨w, i, rfl⟩ | ⟨w, i, hi, rfl⟩
  · left
    refine ⟨w * (coxeterMatrix D.isFiniteType).toCoxeterSystem.simple i, i, ?_⟩
    rw [weylAction_mul_apply, weylAction_simple_single, map_neg]
  · right
    refine ⟨w * (coxeterMatrix D.isFiniteType).toCoxeterSystem.simple i, i, hi, ?_⟩
    rw [weylAction_mul_apply, weylAction_simple_single, map_neg, smul_neg]

end CFSG.StandardType.RCKRP

namespace CFSG.ClassicalInvolution.Phan.PhanE.Res
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open scoped commutatorElement
variable {K : Type} [Group K] {D : UniversalRootDatum K} {i : Fin D.rank} {j : Fin D.rank}

public theorem hmbSP_nsmul_add_nsmul_eq_pair (i j : Fin D.rank) (σ τ : ℤ) (a b : ℕ) :
    a • (σ • (Pi.single i 1 : Fin D.rank → ℤ)) + b • (τ • (Pi.single j 1 : Fin D.rank → ℤ)) =
      pair i j ((a : ℤ) * σ, (b : ℤ) * τ) := by
  rw [pair_apply, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul]

end CFSG.ClassicalInvolution.Phan.PhanE.Res

namespace CFSG.ClassicalInvolution.Phan.PhanE.Res
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open scoped commutatorElement
variable {K : Type} [Group K] {D : UniversalRootDatum K} {i : Fin D.rank} {j : Fin D.rank}

public theorem hmbSP_pair_apply_right (hij : i ≠ j) (z : ℤ × ℤ) :
    pair i j z j = z.2 := by
  simp [pair_apply, hij.symm]

end CFSG.ClassicalInvolution.Phan.PhanE.Res

namespace CFSG.ClassicalInvolution.Phan.PhanE.Res
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open scoped commutatorElement
variable {K : Type} [Group K] {D : UniversalRootDatum K} {i : Fin D.rank} {j : Fin D.rank}

public theorem hmbSP_pair_apply_left (hij : i ≠ j) (z : ℤ × ℤ) :
    pair i j z i = z.1 := by
  simp [pair_apply, hij]

end CFSG.ClassicalInvolution.Phan.PhanE.Res

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem

public theorem exists_eq_weylAction {K : Type*} [Group K] {D : UniversalRootDatum K}
    (hdiv : D.divisible = ∅) {β : Fin D.rank → ℤ} (hβ : β ∈ D.roots) :
    ∃ (w : (coxeterMatrix D.isFiniteType).Group) (i : Fin D.rank),
      β = weylAction D.isFiniteType w (Pi.single i 1) := by
  rcases (show β ∈ roots D.isFiniteType ∅ from hdiv ▸ hβ) with ⟨w, i, rfl⟩ | ⟨w, i, hi, -⟩
  · exact ⟨w, i, rfl⟩
  · simp at hi

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
open scoped Matrix

public theorem _root_.CFSG.StandardType.neg_mem_roots_lat {U' : Type} [Group U'] (Δ : UniversalRootDatum U')
    {α : Fin Δ.rank → ℤ} (hα : α ∈ Δ.roots) : -α ∈ Δ.roots := by
  rcases hα with h | h
  · rcases h with ⟨w, i, rfl⟩
    refine Or.inl ⟨w * (coxeterMatrix Δ.isFiniteType).toCoxeterSystem.simple i, i, ?_⟩
    rw [weylAction_mul_apply, weylAction_simple_single, map_neg]
  · rcases h with ⟨w, i, hi, rfl⟩
    refine Or.inr ⟨w * (coxeterMatrix Δ.isFiniteType).toCoxeterSystem.simple i, i, hi, ?_⟩
    rw [weylAction_mul_apply, weylAction_simple_single, map_neg, smul_neg]

end CFSG.StandardType

namespace CFSG.StandardType.PsiDiag
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem
variable {K : Type*} [Group K] {D : UniversalRootDatum K}

public theorem reflection_mem_roots (i : Fin D.rank) {γ : Fin D.rank → ℤ} (hγ : γ ∈ D.roots) :
    reflection D.cartan i γ ∈ D.roots := by
  have h := weylAction_mem_roots D.isFiniteType
    ((coxeterMatrix D.isFiniteType).toCoxeterSystem.simple i) hγ
  rwa [weylAction_simple] at h

end CFSG.StandardType.PsiDiag

namespace CFSG.StandardType
open CFSG.LieType.Universal
open CFSG.LieType.RootSystem

public theorem exists_weylAction_of_mem_roots {U : Type*} [Group U] (D : UniversalRootDatum U)
    (hdiv : D.divisible = ∅) {γ : Fin D.rank → ℤ} (hγ : γ ∈ D.roots) :
    ∃ (w : (coxeterMatrix D.isFiniteType).Group) (i : Fin D.rank),
      γ = weylAction D.isFiniteType w (Pi.single i 1) := by
  change γ ∈ roots D.isFiniteType D.divisible at hγ
  rw [roots, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq] at hγ
  rcases hγ with ⟨w, i, rfl⟩ | ⟨w, i, hi, rfl⟩
  · exact ⟨w, i, rfl⟩
  · rw [hdiv] at hi
    simp at hi

end CFSG.StandardType
