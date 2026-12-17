module

public import CFSG.Goldschmidt.Steps.GoldTypeBender
public import CFSG.Goldschmidt75.Sec41a
import CFSG.Mathlib.Algebra.Divisibility.Finite
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.SpecificGroups.Quaternion

public section

namespace CFSG.Goldschmidt75

open CFSG.Open CFSG.Goldschmidt Subgroup

variable {X : Type} [Group X] [Finite X]

theorem commute_of_stronglyEmbedded {M : Subgroup X}
    (hM : CFSG.BenderSuzuki.IsStronglyEmbeddedOrder M) (P : Sylow 2 X) {s t : X}
    (hs : s ∈ (P : Subgroup X)) (ht : t ∈ (P : Subgroup X)) (hs2 : s ^ 2 = 1) (ht2 : t ^ 2 = 1) :
    s * t = t * s := by
  have hM' : fusionStronglyEmbedded M :=
    ⟨hM.1, hM.2.1, fun g hg => hM.2.2 g⁻¹ fun h => hg (by simpa using M.inv_mem h)⟩
  by_cases hs1 : s = 1
  · rw [hs1, one_mul, mul_one]
  by_cases ht1 : t = 1
  · rw [ht1, one_mul, mul_one]
  rcases CFSG.Milestones.ctgms_bender_1971_even_rank_one_model_and_strong_embedding_input_3 X M
      hM' with hcyc | ⟨K, N, hK, hN, hKNn, hKN, hKodd, hNodd, hB⟩
  · have hst : (⟨s, hs⟩ : (P : Subgroup X)) = ⟨t, ht⟩ := by
      rcases hcyc P with hc | ⟨r, hr, ⟨e⟩⟩
      · exact eq_of_sq_eq_one_of_isCyclic (Subtype.ext hs2) (Subtype.ext ht2)
          (fun h => hs1 (congrArg Subtype.val h)) (fun h => ht1 (congrArg Subtype.val h))
      · have : NeZero (2 ^ (r - 2)) := ⟨by positivity⟩
        have key : ∀ x : (P : Subgroup X), x ^ 2 = 1 → x ≠ 1 →
            e x = QuaternionGroup.a ((2 ^ (r - 2) : ℕ) : ZMod (2 * 2 ^ (r - 2))) := by
          intro x hx hx1
          apply quaternion_eq_a_of_orderOf_eq_two
          rw [MulEquiv.orderOf_eq]
          exact orderOf_eq_prime hx hx1
        exact e.injective ((key _ (Subtype.ext hs2) fun h => hs1 (congrArg Subtype.val h)).trans
          (key _ (Subtype.ext ht2) fun h => ht1 (congrArg Subtype.val h)).symm)
    rw [show s = t from congrArg Subtype.val hst]
  · have hsN : s ∈ N := mem_of_sq_eq_one_of_odd_index hNodd hs2
    have htN : t ∈ N := mem_of_sq_eq_one_of_odd_index hNodd ht2
    set π := QuotientGroup.mk' (K.subgroupOf N)
    have hPN : IsPGroup 2 ((P.subgroupOf N).map π) := (P.isPGroup.comap_subtype).map π
    obtain ⟨PQ, hPQ⟩ := hPN.exists_le_sylow
    have hsQ : π ⟨s, hsN⟩ ∈ (PQ : Subgroup (N ⧸ K.subgroupOf N)) :=
      hPQ ⟨⟨s, hsN⟩, mem_subgroupOf.mpr hs, rfl⟩
    have htQ : π ⟨t, htN⟩ ∈ (PQ : Subgroup (N ⧸ K.subgroupOf N)) :=
      hPQ ⟨⟨t, htN⟩, mem_subgroupOf.mpr ht, rfl⟩
    have hsZ : π ⟨s, hsN⟩ ∈ CFSG.ComponentClassification.AschbacherToolkit.Bender.sylowCenter
        (PQ : Subgroup (N ⧸ K.subgroupOf N)) := by
      rw [← CFSG.Goldschmidt.GoldType.omega1_eq_sylowCenter_of_bender hB PQ]
      exact G310.mem_omega1 hsQ (by rw [← map_pow]; rw [show
        (⟨s, hsN⟩ : N) ^ 2 = 1 from Subtype.ext hs2, map_one])
    have hcomm := (CFSG.ComponentClassification.AschbacherToolkit.Bender.mem_sylowCenter.mp
      hsZ).2 _ htQ
    rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq] at hcomm
    set c : N := ((⟨t, htN⟩ : N) * ⟨s, hsN⟩)⁻¹ * ((⟨s, hsN⟩ : N) * ⟨t, htN⟩) with hc
    have hmem : (c : X) ∈ K := hcomm
    have hcX : (c : X) = (t * s)⁻¹ * (s * t) := rfl
    have hmemP : (c : X) ∈ (P : Subgroup X) := by
      rw [hcX]
      exact mul_mem (inv_mem (mul_mem ht hs)) (mul_mem hs ht)
    have h1 := eq_one_of_mem_odd_of_mem_sylow P hKodd hmem hmemP
    rw [hcX] at h1
    exact (inv_mul_eq_one.mp h1).symm

end CFSG.Goldschmidt75
