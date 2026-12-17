module

public import CFSG.GroupTheory.ABGLocalTools.CoreLemmas
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.GH74.GLS.LU.Lift
public import CFSG.GH74.Generic.S3.Defs
public import CFSG.GH74.Generic.S45.GL42
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.GH74.Generic.BProg.B3

namespace S3Fusion

open CFSG CFSG.GH74 CFSG.GH74.Generic CFSG.GH74.Generic.S3 CFSG.Blueprint CFSG.ABGLocalTools
  CFSG.Assembly.LowTwoRank Subgroup

variable {G : Type} [Group G] [Finite G]

theorem exists_normalizer_conj {x : G} {T : Subgroup G} (hT : IsSylowOf 2 T (centralizer ({x} : Set G)))
    (g : G) (hTz : ∀ a ∈ T, a * (g * x * g⁻¹) = (g * x * g⁻¹) * a) :
    ∃ n ∈ normalizer (T : Set G), n * x * n⁻¹ = g * x * g⁻¹ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hTy : T ≤ centralizer ({g * x * g⁻¹} : Set G) := fun t ht =>
    mem_centralizer_singleton_iff.mpr (hTz t ht)
  have hC := map_centralizer_singleton_conj x g
  have hinj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
  have hT1 : IsSylowOf 2 (T.map (MulAut.conj g).toMonoidHom)
      (centralizer ({g * x * g⁻¹} : Set G)) := by
    rw [← hC]
    exact ComponentClassification.FooteLit.isSylowOf_map_conj hT g
  have hT2 : IsSylowOf 2 T (centralizer ({g * x * g⁻¹} : Set G)) := by
    refine isSylowOf_of_card hTy ?_
    rw [hT.card_eq, ← hC, Subgroup.card_map_of_injective hinj]
  obtain ⟨k, hk, hkT⟩ := hT1.exists_mem_conj hT2
  refine ⟨k * g, ?_, ?_⟩
  · rw [mem_set_normalizer_iff'']
    intro z
    have h1 := hkT z
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply] at h1
    have e : (k * g)⁻¹ * z * (k * g) = g⁻¹ * (k⁻¹ * z * k) * g := by group
    rw [SetLike.mem_coe, SetLike.mem_coe, e]
    exact h1
  · have hky : k * (g * x * g⁻¹) = g * x * g⁻¹ * k := mem_centralizer_singleton_iff.mp hk
    calc k * g * x * (k * g)⁻¹ = k * (g * x * g⁻¹) * k⁻¹ := by group
      _ = g * x * g⁻¹ * k * k⁻¹ := by rw [hky]
      _ = g * x * g⁻¹ := by group

end S3Fusion
end CFSG.GH74.Generic.BProg.B3
