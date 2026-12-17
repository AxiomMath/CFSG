module

public import CFSG.LocalAnalysis.ComponentClassification.CatFC.CentDS81LieAPI
import CFSG.Mathlib.GroupTheory.Solvable

public noncomputable section

namespace CFSG.ComponentClassification.CatFC.DS81

open Subgroup CFSG CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem hasCompOrSolv_toralCentralizer (τ : Tag) {K : Type} [Field K] [Finite K]
    (hK : ringChar K ≠ 2) (b : Fin τ.rank → Kˣ) (hb : ∀ i, b i = 1 ∨ b i = -1) :
    HasCompOrSolv (toralCentralizer τ K b) := by
  classical
  set χ := maskChar (signTupleBits b) with hχ
  have hker : rootCharKernel b = kernelRoots χ := rootCharKernel_eq_kernelRoots hK hb
  obtain ⟨hSle, hSnorm, hquot, -, -⟩ :=
    odd_toral_involution_centralizer_p_component_root_reduction τ K hK b hb
  obtain ⟨hfin, hfinc, -, hnormS, ⟨μ, -, hμs, -⟩, -⟩ :=
    root_character_kernel_orthogonal_central_product τ K χ
  have := hfinc
  have := Fintype.ofFinite (KernelComponent χ)
  by_cases hall : ∀ i : KernelComponent χ, Group.IsSolvable (componentRootSpan K χ i)
  ·
    left
    have : ∀ i, Group.IsSolvable (componentRootSpan K χ i) := hall
    have : Group.IsSolvable (∀ i : KernelComponent χ, componentRootSpan K χ i) :=
      isSolvable_pi_of_finite
    have hS' : Group.IsSolvable (rootSpan τ K (kernelRoots χ)) :=
      Group.isSolvable_of_surjective hμs
    have hS : Group.IsSolvable (rootSpan τ K (rootCharKernel b)) := by
      rw [hker]; exact hS'
    have hSsub : Group.IsSolvable
        ((rootSpan τ K (rootCharKernel b)).subgroupOf (toralCentralizer τ K b)) :=
      Group.isSolvable_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hSle).symm.toMonoidHom)
        (Subgroup.subgroupOfEquivOfLe hSle).symm.surjective
    have := hquot
    exact Group.isSolvable_of_ker_le_range
      (((rootSpan τ K (rootCharKernel b)).subgroupOf (toralCentralizer τ K b)).subtype)
      (QuotientGroup.mk' ((rootSpan τ K (rootCharKernel b)).subgroupOf (toralCentralizer τ K b)))
      (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    right
    have hq : IsQuasisimple (componentRootSpan K χ i) :=
      (OddToralOrdinary.componentRootSpan_quasisimple_or_solvable hK χ rfl i).resolve_right hi
    have hle1 : componentRootSpan K χ i ≤ rootSpan τ K (rootCharKernel b) := by
      rw [hker]; exact (hnormS i).1
    have hle : componentRootSpan K χ i ≤ toralCentralizer τ K b := hle1.trans hSle
    refine ⟨(componentRootSpan K χ i).subgroupOf (toralCentralizer τ K b),
      LocalCores.isQuasisimple_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hle).symm hq, ?_⟩
    have hnz : rootSpan τ K (rootCharKernel b) ≤
        Subgroup.normalizer (componentRootSpan K χ i : Set (ModGL τ K)) := by
      rw [hker]; exact rootSpan_le_normalizer (K := K) (χ := χ) i
    have hN2le : (componentRootSpan K χ i).subgroupOf (toralCentralizer τ K b) ≤
        (rootSpan τ K (rootCharKernel b)).subgroupOf (toralCentralizer τ K b) :=
      Subgroup.comap_mono hle1
    have hN2norm : (((componentRootSpan K χ i).subgroupOf (toralCentralizer τ K b)).subgroupOf
        ((rootSpan τ K (rootCharKernel b)).subgroupOf (toralCentralizer τ K b))).Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer hN2le]
      intro g hg
      rw [Subgroup.mem_normalizer_iff]
      intro h
      have hgS : ((g : toralCentralizer τ K b) : ModGL τ K) ∈
          rootSpan τ K (rootCharKernel b) := hg
      have := Subgroup.mem_normalizer_iff.1 (hnz hgS) ((h : toralCentralizer τ K b) : ModGL τ K)
      simpa [Subgroup.mem_subgroupOf] using this
    exact Subgroup.IsSubnormal.trans hN2le hN2norm.isSubnormal hSnorm.isSubnormal

end CFSG.ComponentClassification.CatFC.DS81
