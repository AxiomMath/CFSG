module

public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Quasithin.EmptyFaithful.ModGRed2

public section

namespace CFSG.Quasithin.ModH

open CFSG.ComponentClassification.OuterAutomorphisms

theorem inner_of_equiv_of_inner {Q Γ : Type} [Group Q] [Group Γ] (e : Q ≃* Γ)
    (hinn : ∀ α : MulAut Γ, ∃ g : Γ, MulAut.conj g = α) (hcen : Subgroup.center Γ = ⊥) :
    (∀ α : MulAut Q, ∃ q : Q, MulAut.conj q = α) ∧ Subgroup.center Q = ⊥ := by
  refine ⟨fun α => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hinn ((e.symm.trans α).trans e)
    refine ⟨e.symm g, ?_⟩
    ext x
    have h1 := congrArg (fun φ : MulAut Γ => φ (e x)) hg
    simp only [MulAut.conj_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at h1 ⊢
    apply e.injective
    simpa using h1
  · rw [eq_bot_iff]
    intro q hq
    have : e q ∈ Subgroup.center Γ := by
      rw [← Subgroup.map_center_eq e]
      exact ⟨q, hq, rfl⟩
    rw [hcen, Subgroup.mem_bot] at this
    have : q = 1 := e.injective (by simpa using this)
    simp [this]

end CFSG.Quasithin.ModH
