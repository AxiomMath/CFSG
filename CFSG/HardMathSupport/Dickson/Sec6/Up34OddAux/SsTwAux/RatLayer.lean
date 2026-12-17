module

public import CFSG.HardMathSupport.Dickson.Sec6.Up34OddAux.SsTwAux.LayerGen

public section

namespace CFSG.HardMathSupport.Dickson.Sec6

open CFSG CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.AlgebraicGroups CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.HardMathSupport.Timmesfeld.LangTorus CFSG.HardMathSupport.Timmesfeld.CrossChar

theorem SsBig.exists_subgroupOf {ℓ : ℕ} {G : Type*} [Group G] {R : Subgroup G} (h : SsBig ℓ R) :
    ∃ V : Subgroup ↥R, IsPGroup ℓ V ∧ 8 ≤ Nat.card V := by
  obtain ⟨V, hV, hp, h8⟩ := h
  refine ⟨V.subgroupOf R, ?_, ?_⟩
  · exact hp.of_surjective (Subgroup.subgroupOfEquivOfLe hV).symm.toMonoidHom
      (MulEquiv.surjective _)
  · rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hV).toEquiv]
    exact h8

section Layer

variable {τ : Tag} {L : Type}
  [Field L] [IsAlgClosed L] {p : ℕ}

theorem ssTw_exists_f (S : LangSetup τ L p) {ℓ : ℕ} [hch : CharP L ℓ] :
    ∃ f : ℕ, 1 ≤ f ∧ S.D.q = ℓ ^ f := by
  obtain ⟨ℓ', f, hℓ', hchar, hf, hq⟩ := S.exists_char_pow
  have : ℓ' = ℓ := CharP.eq L hchar hch
  subst this
  exact ⟨f, hf, hq⟩

theorem ssTw_exists_pgroup_of_layer (S : LangSetup τ L p) {a : Fin τ.rank → Lˣ}
    (i : KernelComponent (rootCharHom a))
    (hρ : ∀ γ ∈ componentRoots (rootCharHom a) i, S.ρ γ ∈ componentRoots (rootCharHom a) i)
    {ℓ : ℕ}
    (hP : SsQB ℓ (rootSpan τ L (componentRoots (rootCharHom a) i) ⊓ S.D.model)) :
    ∃ V : Subgroup ↥(rationalComponent S.ρ S.Γ (rootCharHom a) i), IsPGroup ℓ V ∧
      8 ≤ Nat.card V := by
  have heq := Timmesfeld.LangTorus.rationalComponent_eq_rootSpan_inf_model_of_layer S i hρ hP.1
  rw [heq]
  exact hP.2.exists_subgroupOf

end Layer

end CFSG.HardMathSupport.Dickson.Sec6
