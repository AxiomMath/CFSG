module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.End

public section

namespace CFSG.LocalAnalysis.ComponentInitial

namespace LinearFlag

variable {G Ω : Type*} [Group G] [MulAction G Ω]

theorem apply_smul_eq_smul_apply (η : Ω → Subgroup G) (hη : Function.Injective η)
    (hequiv : ∀ (g : G) (ω : Ω), η (g • ω) = (η ω).map (MulAut.conj g).toMonoidHom)
    (γ : MulAut G) (f : Ω → Ω) (hγ : ∀ ω, (η ω).map γ.toMonoidHom = η (f ω)) (g : G)
    (ω : Ω) : f (g • ω) = γ g • f ω := by
  apply hη
  rw [← hγ (g • ω), hequiv g ω, hequiv (γ g) (f ω), ← hγ ω, Subgroup.map_map,
    Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

theorem equivariant_subgroup_rigidity [FaithfulSMul G Ω] (η : Ω → Subgroup G)
    (hη : Function.Injective η)
    (hequiv : ∀ (g : G) (ω : Ω), η (g • ω) = (η ω).map (MulAut.conj g).toMonoidHom)
    (α β : MulAut G) (f : Ω → Ω) (hf : Function.Bijective f)
    (hα : ∀ ω, (η ω).map α.toMonoidHom = η (f ω))
    (hβ : ∀ ω, (η ω).map β.toMonoidHom = η (f ω)) : α = β := by
  ext g
  refine eq_of_smul_eq_smul (α := Ω) fun ω => ?_
  obtain ⟨ω', rfl⟩ := hf.2 ω
  rw [← apply_smul_eq_smul_apply η hη hequiv α f hα, apply_smul_eq_smul_apply η hη hequiv β f hβ]

end LinearFlag

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.OddStandard.SmallF3.Omega

public theorem fk_congr_congr_symm {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (α : MulAut H) : MulAut.congr e (MulAut.congr e.symm α) = α :=
  MulEquiv.ext fun y => by simp [MulAut.congr_apply]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.ComponentClassification.GrSLit.L34Tw.Map
open CFSG
open Subgroup
variable {G : Type} [Group G] {K : Subgroup G} {t : G}

public theorem inv_not_mem (htK : t ∉ normalizer (K : Set G)) :
    t⁻¹ ∉ normalizer (K : Set G) := fun h => htK (by simpa using inv_mem h)

end CFSG.ComponentClassification.GrSLit.L34Tw.Map

namespace CFSG.GH74.Generic.BProg.B3.S3T5L3
open Subgroup
open CFSG
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag
variable {K : Type} [Group K]

public theorem congr_apply_apply {P : Type} [Group P] (e₁ : K ≃* P) (α : MulAut K) (k : K) :
    MulAut.congr e₁ α (e₁ k) = e₁ (α k) := by
  simp [MulAut.congr_apply]

end CFSG.GH74.Generic.BProg.B3.S3T5L3

namespace CFSG.HardMathSupport.Dickson.Sec6.I923

end CFSG.HardMathSupport.Dickson.Sec6.I923

namespace CFSG

public theorem congr_mul_self_eq_one {K S : Type} [Group K] [Group S] (e : K ≃* S) {α : MulAut K}
    (hα : α * α = 1) : MulAut.congr e α * MulAut.congr e α = 1 := by
  rw [← map_mul, hα, map_one]

end CFSG

namespace CFSG

public theorem t2021Layer_le_normalizer_map_conj {S : Type} [Group S] {E : Subgroup (MulAut S)}
    {Y : Subgroup S} (hEY : ∀ φ ∈ E, ∀ y ∈ Y, φ y ∈ Y) :
    E ≤ Subgroup.normalizer (Y.map (MulAut.conj : S →* MulAut S) : Set (MulAut S)) := by
  have key : ∀ φ ∈ E, ∀ c ∈ Y.map (MulAut.conj : S →* MulAut S),
      φ * c * φ⁻¹ ∈ Y.map (MulAut.conj : S →* MulAut S) := by
    rintro φ hφ _ ⟨y, hy, rfl⟩
    refine ⟨φ y, hEY φ hφ y hy, ?_⟩
    ext x
    simp [MulAut.conj_apply, MulAut.mul_apply]
  intro φ hφ
  rw [Subgroup.mem_normalizer_iff]
  intro c
  refine ⟨key φ hφ c, fun hc => ?_⟩
  have h := key φ⁻¹ (E.inv_mem hφ) _ hc
  simpa [mul_assoc] using h

end CFSG

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSF4Pure

public theorem map_map_symm {K G : Type*} [Group K] [Group G] (e : K ≃* G) (H : Subgroup K) :
    (H.map (e : K →* G)).map (e.symm : G →* K) = H := by
  rw [Subgroup.map_map]
  have : (e.symm : G →* K).comp (e : K →* G) = MonoidHom.id K := by
    ext x
    simp
  rw [this, Subgroup.map_id]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSF4Pure

namespace CFSG.ClassicalInvolution.Q3.TC.Thin
variable {G : Type} [Group G]

public theorem map_inclusion_subgroupOf {H H' : Subgroup G} (hle : H ≤ H') {M : Subgroup G}
    (hM : M ≤ H) : (M.subgroupOf H).map (Subgroup.inclusion hle) = M.subgroupOf H' := by
  ext ⟨y, hy'⟩
  constructor
  · rintro ⟨⟨z, hz⟩, hzM, he⟩
    have hzy : z = y := congrArg Subtype.val he
    subst hzy
    exact Subgroup.mem_subgroupOf.mpr (Subgroup.mem_subgroupOf.mp hzM)
  · intro hyM
    have hyM' : y ∈ M := Subgroup.mem_subgroupOf.mp hyM
    exact ⟨⟨y, hM hyM'⟩, Subgroup.mem_subgroupOf.mpr hyM', rfl⟩

end CFSG.ClassicalInvolution.Q3.TC.Thin

namespace CFSG.LieType.Chevalley.MaxTorusPart
set_option autoImplicit false
variable {G : Type*} [Group G]

public theorem map_conj_le {E H : Subgroup G} (hE : E ≤ H) {g : G} (hg : g ∈ H) :
    E.map (MulAut.conj g).toMonoidHom ≤ H := by
  rintro _ ⟨x, hx, rfl⟩
  exact H.mul_mem (H.mul_mem hg (hE hx)) (H.inv_mem hg)

end CFSG.LieType.Chevalley.MaxTorusPart
