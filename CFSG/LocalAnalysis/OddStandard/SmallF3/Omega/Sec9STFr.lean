module

public import CFSG.GH74.Filter.Small.Eigenbasis
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.Matrix.Rank
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.FieldTheory.Finite.Basic
import CFSG.Mathlib.NumberTheory.LucasPrimality

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

private def sec9t_end {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type} [Group E]
    (ρ : E →* (V ≃ₗ[ZMod 3] V)) : E →* Module.End (ZMod 3) V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ

private lemma sec9t_end_apply {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type}
    [Group E] (ρ : E →* (V ≃ₗ[ZMod 3] V)) (g : E) :
    sec9t_end ρ g = ((ρ g : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V) := rfl

private lemma sec9t_end_comm {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type}
    [Group E] (ρ : E →* (V ≃ₗ[ZMod 3] V)) (hE : ∀ g : E, g * g = 1) :
    ∀ g h : E, Commute (sec9t_end ρ g) (sec9t_end ρ h) := by
  intro g h
  rw [commute_iff_eq, ← map_mul, ← map_mul, exp_two_comm hE g h]

private lemma sec9t_end_sq {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type}
    [Group E] (ρ : E →* (V ≃ₗ[ZMod 3] V)) (hE : ∀ g : E, g * g = 1) :
    ∀ g : E, sec9t_end ρ g ^ 2 = 1 := by
  intro g
  have hg : g ^ 2 = 1 := by rw [pow_two, hE g]
  rw [← map_pow, hg, map_one]

theorem sec9t_exists_frame {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [FiniteDimensional (ZMod 3) V] {E : Type} [Group E] [Finite E]
    (ρ : E →* (V ≃ₗ[ZMod 3] V)) (hρ : Function.Injective ρ) (hE : ∀ g : E, g * g = 1) :
    ∃ (b : Module.Basis (Fin (Module.finrank (ZMod 3) V)) (ZMod 3) V)
      (A : E → Finset (Fin (Module.finrank (ZMod 3) V))),
      Function.Injective A ∧
        (∀ g : E, (A g).card = Module.finrank (ZMod 3)
          (LinearMap.range (((ρ g : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V) - 1))) ∧
        ∀ (g : E) (i : Fin (Module.finrank (ZMod 3) V)),
          (ρ g : V ≃ₗ[ZMod 3] V) (b i) = (if i ∈ A g then (-1 : ZMod 3) else 1) • b i := by
  classical
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  let f : E →* Module.End (ZMod 3) V := sec9t_end ρ
  have hf : ∀ g : E, f g = ((ρ g : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V) :=
    fun g => sec9t_end_apply ρ g
  have hcomm : ∀ i j : E, Commute (f i) (f j) := sec9t_end_comm ρ hE
  have hsq : ∀ i : E, f i ^ 2 = 1 := sec9t_end_sq ρ hE
  obtain ⟨b, μ, hb⟩ :=
    CFSG.GH74.Filter.exists_basis_common_eigenvectors_of_sq_eq_one h2 f hcomm hsq
  have hμ : ∀ g j, μ g j = 1 ∨ μ g j = -1 := sec9e_mu_eq_one_or_neg_one hb hsq
  refine ⟨b, fun g => Finset.univ.filter (fun j => μ g j = -1), ?_, ?_, ?_⟩
  · exact sec9e_injective ρ hρ hf hb hμ
  · intro g
    rw [← hf g]
    exact sec9e_card hb hμ g
  · intro g i
    have hA : f g (b i) =
        (if i ∈ Finset.univ.filter (fun j => μ g j = -1) then (-1 : ZMod 3) else 1) • b i := by
      rw [hb g i]
      by_cases hi : i ∈ Finset.univ.filter (fun j => μ g j = -1)
      · rw [ite_eq_left hi]
        have hgt : μ g i = -1 := by simpa using hi
        rw [hgt]
      · rw [ite_eq_right hi]
        have hne : μ g i ≠ -1 := by simpa using hi
        rcases hμ g i with h | h
        · rw [h, one_smul]
        · exact absurd h hne
    have hcoe : (ρ g : V ≃ₗ[ZMod 3] V) (b i) =
        ((ρ g : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V) (b i) := rfl
    rw [hcoe, ← hf g]
    exact hA

end CFSG.OddStandard.SmallF3.Omega
