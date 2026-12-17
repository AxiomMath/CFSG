module

public import CFSG.GroupTheory.ABGLocalTools.Basic
import CFSG.LocalAnalysis.SignalizerFunctor.PrimeValueHull

namespace CFSG.ABGLocalTools
open Subgroup
open scoped Pointwise
variable {H : Type*} [Group H] [Finite H]

public theorem exists_invariant_isSylowOf_ge_of_coprime {q r : ℕ} (hq : q.Prime) (hr : r.Prime)
    {A K P : Subgroup H} (hA : IsPGroup q A) (hAK : A ≤ normalizer (K : Set H))
    (hK : ¬ q ∣ Nat.card K) (hPK : P ≤ K) (hP : IsPGroup r P)
    (hAP : A ≤ normalizer (P : Set H)) :
    ∃ R : Subgroup H, IsSylowOf r R K ∧ P ≤ R ∧ A ≤ normalizer (R : Set H) := by
  let _action := CFSG.SignalizerFunctor.Helpers.conjugationAction A K hAK
  obtain ⟨Q, hPQ, hQ⟩ := CFSG.SignalizerFunctor.Helpers.invariant_sylow_containing q r hq hr hA
    ((Nat.Prime.coprime_iff_not_dvd hq).mpr hK) (P.subgroupOf K) hP.comap_subtype
    (SignalizerFunctor.Helpers.normalized_subgroupOf_invariant A K P hAK hAP)
  refine ⟨(Q : Subgroup K).map K.subtype, ⟨Q, rfl⟩, ?_, ?_⟩
  · rw [← Subgroup.map_subgroupOf_eq_of_le hPK]
    exact Subgroup.map_mono hPQ
  · apply CFSG.SignalizerFunctor.Helpers.invariant_subgroup_map_normalized A K hAK
    change ∀ a : A, ∀ x ∈ (Q : Subgroup K), a • x ∈ (Q : Subgroup K)
    intro a x hx
    have hmem := Subgroup.smul_mem_pointwise_smul x a (Q : Subgroup K) hx
    rwa [← Sylow.pointwise_smul_def, hQ a] at hmem

end CFSG.ABGLocalTools
