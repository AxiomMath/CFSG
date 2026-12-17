module

public import CFSG.GroupTheory.ABGLocalTools.Basic
import CFSG.Mathlib.GroupTheory.Sylow

namespace CFSG.LocalAnalysis.RankThreeUC
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem exists_conj_mem_of_isSylowOf {p : ℕ} [Fact p.Prime] {M T S : Subgroup G}
    (hT : CFSG.ABGLocalTools.IsSylowOf p T M) (hS : IsPGroup p S) (hSM : S ≤ M) :
    ∃ g ∈ M, ∀ s ∈ S, g * s * g⁻¹ ∈ T := by
  obtain ⟨T', rfl⟩ := hT
  obtain ⟨P, hP⟩ := (hS.comap_subtype (K := M)).exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq M P T'
  refine ⟨g, g.2, fun s hs => ?_⟩
  have h2 : (MulAut.conj g) ⟨s, hSM hs⟩ ∈ ((g • P : Sylow p M) : Subgroup M) := by
    rw [sylow_smul_subgroup_eq]
    exact Subgroup.mem_map_of_mem _ (hP hs)
  rw [hg] at h2
  exact ⟨_, h2, rfl⟩

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.CGT.PushingUpLit.A78G0
open CFSG.ABGLocalTools
variable {X : Type} [Group X] [Finite X]

public theorem isSylowOf_of_mem_normalizer {R C : Subgroup X} (hRC : R ≤ C) (hR : IsPGroup 2 R)
    (h : ∀ x ∈ C, x ∈ Subgroup.normalizer (R : Set X) → (∃ k : ℕ, x ^ 2 ^ k = 1) → x ∈ R) :
    IsSylowOf 2 R C := by
  have hR' : IsPGroup 2 (R.subgroupOf C) := hR.comap_subtype
  obtain ⟨S, hS⟩ := exists_sylow_eq_of_normalizer hR' (fun x hx hx2 => by
    have hxN : (x : X) ∈ Subgroup.normalizer (R : Set X) := by
      rw [Subgroup.mem_normalizer_iff] at hx ⊢
      intro r
      constructor
      · intro hr
        have := (hx ⟨r, hRC hr⟩).1 (Subgroup.mem_subgroupOf.2 hr)
        exact Subgroup.mem_subgroupOf.1 this
      · intro hr
        have hrC : r ∈ C := by
          have h1 : (x : X)⁻¹ * ((x : X) * r * (x : X)⁻¹) * x ∈ C :=
            C.mul_mem (C.mul_mem (C.inv_mem x.2) (hRC hr)) x.2
          simpa [mul_assoc] using h1
        have := (hx ⟨r, hrC⟩).2 (Subgroup.mem_subgroupOf.2 hr)
        exact Subgroup.mem_subgroupOf.1 this
    exact Subgroup.mem_subgroupOf.2 (h x x.2 hxN (by
      obtain ⟨k, hk⟩ := hx2
      exact ⟨k, by simpa using congrArg Subtype.val hk⟩)))
  exact ⟨S, by rw [hS, Subgroup.map_subgroupOf_eq_of_le hRC]⟩

end CFSG.CGT.PushingUpLit.A78G0

namespace CFSG.LocalAnalysis.RankThreeUC.S15

public theorem normalizer_inf_le_of_sylow_aux2 {X : Type} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    {K P P' : Subgroup X} (h : CFSG.ABGLocalTools.IsSylowOf p P K)
    (h' : CFSG.ABGLocalTools.IsSylowOf p P' K) :
    ∃ g ∈ K, P' = P.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨Q, rfl⟩ := h
  obtain ⟨Q', rfl⟩ := h'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K Q Q'
  exact ⟨(g : X), g.2, by rw [← hg, exists_yComponent_dvd_aux_map_subtype_smul]⟩

end CFSG.LocalAnalysis.RankThreeUC.S15
