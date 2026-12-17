module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.FamilyGL3Tools
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Lemma2813

section
open CFSG.Open Subgroup CFSG.QuasithinUnique.Setup.Family
open scoped Pointwise

variable {A : Type} [Group A] [Finite A] {X K R P : Subgroup A}

end

section
open CFSG.Open Subgroup CFSG.QuasithinUnique.Setup.Family

variable {A : Type} [Group A] [Finite A] {K : Subgroup A}

omit [Finite A] in
theorem conj_mem_pCoreOf {x : A} (hx : x ∈ normalizer (K : Set A)) {n : A}
    (hn : n ∈ pCoreOf 2 K) : x * n * x⁻¹ ∈ pCoreOf 2 K := by
  have hxK : ∀ k : A, k ∈ K ↔ x * k * x⁻¹ ∈ K := mem_normalizer_iff.1 hx
  have hxK' : ∀ k : A, k ∈ K ↔ x⁻¹ * k * x ∈ K := mem_normalizer_iff''.1 hx
  let φ : ↥K ≃* ↥K :=
    { toFun := fun k => ⟨x * k * x⁻¹, (hxK k).1 k.2⟩
      invFun := fun k => ⟨x⁻¹ * k * x, (hxK' k).1 k.2⟩
      left_inv := fun k => Subtype.ext (by simp [mul_assoc])
      right_inv := fun k => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  obtain ⟨n', hn', rfl⟩ := Subgroup.mem_map.1 hn
  have hmap := CFSG.pCore_map_iso 2 φ
  have hφ : φ n' ∈ CFSG.pCore 2 ↥K := by
    rw [← hmap]
    exact Subgroup.mem_map_of_mem _ hn'
  exact Subgroup.mem_map.2 ⟨φ n', hφ, rfl⟩

omit [Finite A] in
theorem normalizer_le_normalizer_pCoreOf {Y : Subgroup A} (hY : Y ≤ normalizer (K : Set A)) :
    Y ≤ normalizer (pCoreOf 2 K : Set A) := by
  intro x hx
  refine mem_normalizer_iff.2 fun n => ⟨conj_mem_pCoreOf (hY hx), fun hn => ?_⟩
  have := conj_mem_pCoreOf (hY (Y.inv_mem hx)) hn
  simpa [mul_assoc] using this
end

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Lemma2813
