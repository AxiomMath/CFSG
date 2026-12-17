module

public import CFSG.HardMathSupport.Solomon.LocalBalance.BarAut
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Yardstones.Md0ec50421ce4.Definitions

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.HardMathSupport.Solomon.LocalBalance
open CFSG.ComponentClassification.PerfectAutomorphisms
open CFSG.ComponentClassification.OuterAutomorphisms
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem inducesInnerMod_of_inner {p : ℕ} {J : Subgroup G}
    [Group.IsPerfect (PQuot p J)] {g : G} (hg : g ∈ Subgroup.normalizer (J : Set G))
    (h : centerQuotientHom (PQuot p J) (barAut p J ⟨g⁻¹, Subgroup.inv_mem _ hg⟩) ∈
      inner (PSimple p J)) : InducesInnerMod p J g := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (PQuot p J)) m
  have hu : barAut p J ⟨g⁻¹, Subgroup.inv_mem _ hg⟩ = MulAut.conj u :=
    (centerQuotientHom_injective (PQuot p J)) (hm.symm.trans (ComponentClassification.PerfectAutomorphisms.centerQuotientHom_conj u).symm)
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective u
  set γ : ↥(Subgroup.normalizer (J : Set G)) := ⟨g⁻¹, Subgroup.inv_mem _ hg⟩ with hγ
  refine ⟨((w : ↥J) : G)⁻¹, J.inv_mem w.2, fun y hy => ?_⟩
  have hs : ∀ y : ↥J, ((J.normalizerMonoidHom γ y : ↥J) : G) = g⁻¹ * y * g := fun y => by
    change (g⁻¹ : G) * y * (g⁻¹)⁻¹ = _
    rw [inv_inv]
  have h1 : barAut p J γ (QuotientGroup.mk ⟨y, hy⟩) =
      QuotientGroup.mk (w * ⟨y, hy⟩ * w⁻¹) := by
    rw [hu, MulAut.conj_apply]
    rfl
  rw [barAut_mk] at h1
  have h2 : (((w * ⟨y, hy⟩ * w⁻¹)⁻¹ * J.normalizerMonoidHom γ ⟨y, hy⟩ : ↥J) : G) ∈
      GLAPPrimeCoreOf p J :=
    Subgroup.mem_map_of_mem J.subtype (QuotientGroup.eq.1 h1.symm)
  have h3 : (((w * ⟨y, hy⟩ * w⁻¹)⁻¹ * J.normalizerMonoidHom γ ⟨y, hy⟩ : ↥J) : G) =
      (((w : G)⁻¹)⁻¹ * y * (w : G)⁻¹)⁻¹ * (g⁻¹ * y * g) := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hs, inv_inv]
  rwa [h3] at h2

end CFSG.LocalAnalysis.GLTheoremA
