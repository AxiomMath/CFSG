module

public import CFSG.HardMathSupport.Timmesfeld.LangTorus.Defs
public import CFSG.HardMathSupport.Timmesfeld.LocalTwo.LangSylow

public section

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus

open CFSG.Open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Timmesfeld.Coordinator
  CFSG.HardMathSupport.Timmesfeld.CrossChar CFSG.HardMathSupport.Timmesfeld.LocalTwo
  CFSG.HardMathSupport.Timmesfeld.DefChar
  CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.AlgebraicGroups
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

set_option linter.unusedSectionVars false

namespace LangSetup

variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p : ℕ} (S : LangSetup τ L p)

theorem Γ_le_model : S.Γ ≤ S.D.model := Subgroup.commutator_le_self _

theorem finite_Γ : Finite S.Γ := by
  have := S.finite
  exact Finite.of_injective (Subgroup.inclusion S.Γ_le_model) (Subgroup.inclusion_injective _)

end LangSetup

theorem LangSetup.exists_conj_le {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p : ℕ}
    (S : LangSetup τ L p) (hsyl : ∃ S₀ : Sylow p S.Γ,
      (S₀ : Subgroup S.Γ) ≤ S.D.torus.subgroupOf S.Γ)
    {F : Subgroup (ModGL τ L)} (hFΓ : F ≤ S.Γ) (hF : ∀ x ∈ F, x ^ p = 1) :
    ∃ h ∈ S.Γ, F.map (MulAut.conj h).toMonoidHom ≤ S.E := by
  have : Fact p.Prime := ⟨S.hp⟩
  have := S.finite_Γ
  obtain ⟨S₀, hS₀⟩ := hsyl
  refine exists_conj_le_of_sylow_torsion_modGL (T := S.D.torus ⊓ S.Γ) S₀ ?_
    (fun x hx hxp => S.E_all x hx hxp) hFΓ hF
  intro x hx
  have := hS₀ hx
  rw [Subgroup.mem_subgroupOf] at this ⊢
  exact Subgroup.mem_inf.2 ⟨this, x.2⟩

end CFSG.HardMathSupport.Timmesfeld.LangTorus
