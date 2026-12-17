module

public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.ThirdParty.QiuzhenCFSG.Glauberman.Theorem5_1

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG
open Subgroup
variable {Y : Type} [Group Y] [Finite Y]

public theorem onan_hypotheses (R : Sylow 3 Y) (K : Subgroup Y) [K.Normal] {z : Y} (hzK : z ∈ K)
    (hzc : ∀ k ∈ K, z * k = k * z) (hz3 : orderOf z = 3) (hZp : IsPGroup 3 (center K))
    (hZc : IsCyclic (center K))
    (hexp : ∀ T : Sylow 3 K, ∀ t ∈ (T : Subgroup K), t ^ 3 = 1)
    (hcomm : ∀ T : Sylow 3 K, ∀ x ∈ (T : Subgroup K), ∀ y ∈ (T : Subgroup K),
      x * y * x⁻¹ * y⁻¹ ∈ center K) :
    (∀ t ∈ (R : Subgroup Y) ⊓ K, t ^ 3 = 1) ∧
      ∀ x ∈ (R : Subgroup Y) ⊓ K, ∀ y ∈ (R : Subgroup Y) ⊓ K,
        x * y * x⁻¹ * y⁻¹ ∈ zpowers z := by
  obtain ⟨T, hT⟩ := CFSG.Glauberman.sylow_inf_normal R (N := K)
  have hmemT : ∀ (t : Y) (ht : t ∈ (R : Subgroup Y) ⊓ K), (⟨t, ht.2⟩ : K) ∈ (T : Subgroup K) := by
    intro t ht
    rw [hT, Subgroup.mem_subgroupOf]
    exact ht
  have hzc' : (⟨z, hzK⟩ : K) ∈ center K := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact Subtype.ext (hzc g g.2).symm
  have hZle : ∀ w : center K, w ∈ zpowers (⟨⟨z, hzK⟩, hzc'⟩ : center K) := by
    refine le_zpowers_of_cyclic_of_exponent_three hZc (fun w => ?_) ?_
    · have hw : (w : K) ∈ (T : Subgroup K) := hZp.le_sylow_of_normal T w.2
      exact Subtype.ext (hexp T _ hw)
    · rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, hz3]
  have hcenter : ∀ c : K, c ∈ center K → (c : Y) ∈ zpowers z := by
    intro c hc
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hZle ⟨c, hc⟩)
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
    simpa using congrArg (fun u : center K => ((u : K) : Y)) hn
  refine ⟨fun t ht => ?_, fun x hx y hy => ?_⟩
  · simpa using congrArg Subtype.val (hexp T _ (hmemT t ht))
  · exact hcenter _ (hcomm T _ (hmemT x hx) _ (hmemT y hy))

end CFSG.LocalAnalysis.RankThreeTheoremC
