module

public import CFSG.Sporadic.Co2HeavyInputs
public import CFSG.Sporadic.Co2Inv
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Lin2.In23ExamKRank
public import CFSG.Sporadic.Schreier.J4SSylowBase

public section

namespace CFSG.Sporadic.Co2Heavy

open CFSG.Sporadic.Co2Inv CFSG.Sporadic.Co2Rank CFSG.Sporadic.SmallF2.Native CFSG.Blueprint
open CFSG.QuasithinUnique.Lin2.RankCert
open CFSG.Sporadic.SmallF2

theorem card_le_card_finset {α : Type*} [Finite α] (T : Finset ℕ) (φ : α → ℕ)
    (hφ : Function.Injective φ) (hmem : ∀ x, φ x ∈ T) : Nat.card α ≤ T.card := by
  have h := Nat.card_le_card_of_injective (fun x => (⟨φ x, hmem x⟩ : T))
    (fun x y hxy => hφ (congrArg Subtype.val hxy))
  simpa using h

section Rows

set_option linter.unusedSectionVars false

theorem eltS_val_hRow {k : ℕ} (hk : k < sOrder) :
    (eltS k).val.val = rowsMatrix 22 (hRow k) := eltS_val k hk

end Rows

section Conj

theorem exists_conj_mem_sylowS_of_isPGroup {E : Subgroup NativeSporadic.Co2}
    (hE : IsPGroup 2 E) : ∃ g : NativeSporadic.Co2, ∀ x ∈ E, g * x * g⁻¹ ∈ sylowS := by
  obtain ⟨Q, hQ⟩ := hE.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq NativeSporadic.Co2 Q sylowS'
  refine ⟨g, fun x hx => ?_⟩
  rw [← coe_sylowS', ← hg, Sylow.coe_subgroup_smul]
  exact Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) (Q : Subgroup NativeSporadic.Co2)
    (hQ hx)

end Conj

end CFSG.Sporadic.Co2Heavy
