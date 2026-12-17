module

public import CFSG.HardMathSupport.Timmesfeld.LangTorus.Defs
public import CFSG.HardMathSupport.Timmesfeld.RootAut.Linear

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open CFSG.HardMathSupport.Timmesfeld.RootAut
open scoped MatrixGroups
set_option linter.unusedSectionVars false
variable {τ : Tag} {L : Type} [Field L] [IsAlgClosed L] {p : ℕ} (S : LangSetup τ L p)

public theorem outer_isIsometry_rho {Ψ : Set (Fin τ.rank → ℤ)} {s : ℕ}
    (hs : (S.ρ : (Fin τ.rank → ℤ) → _)^[s] '' Ψ = Ψ) :
    IsIsometry Ψ ((S.ρ : (Fin τ.rank → ℤ) → _)^[s]) := by
  have hinj : Function.Injective ((S.ρ : (Fin τ.rank → ℤ) → _)^[s]) :=
    S.ρ.injective.iterate s
  have hform : ∀ n : ℕ, ∀ γ δ, iform ((S.ρ : (Fin τ.rank → ℤ) → _)^[n] γ)
      ((S.ρ : (Fin τ.rank → ℤ) → _)^[n] δ) = iform γ δ := by
    intro n
    induction n with
    | zero => intro γ δ; rfl
    | succ n ih =>
      intro γ δ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', S.frob.iform_eq, ih]
  have hneg : ∀ n : ℕ, ∀ γ, (S.ρ : (Fin τ.rank → ℤ) → _)^[n] (-γ) =
      -(S.ρ : (Fin τ.rank → ℤ) → _)^[n] γ := by
    intro n
    induction n with
    | zero => intro γ; rfl
    | succ n ih =>
      intro γ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, S.frob.neg_eq]
  refine ⟨⟨fun γ hγ => ?_, hinj.injOn, fun γ hγ => ?_⟩, fun γ _ δ _ => hform s γ δ,
    fun γ _ => hneg s γ⟩
  · rw [← hs]
    exact Set.mem_image_of_mem _ hγ
  · rw [hs]
    exact hγ

end CFSG.HardMathSupport.Timmesfeld.LangTorus
