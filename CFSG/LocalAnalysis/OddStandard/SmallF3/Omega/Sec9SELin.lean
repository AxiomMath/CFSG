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

private def sec9eEnd {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type} [Group E]
    (ρ : E →* (V ≃ₗ[ZMod 3] V)) : E →* Module.End (ZMod 3) V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ

private lemma sec9eEnd_apply {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type}
    [Group E] (ρ : E →* (V ≃ₗ[ZMod 3] V)) (g : E) :
    sec9eEnd ρ g = ((ρ g : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V) := rfl

private lemma sec9eEnd_comm {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type}
    [Group E] (ρ : E →* (V ≃ₗ[ZMod 3] V)) (hE : ∀ g : E, g * g = 1) :
    ∀ g h : E, Commute (sec9eEnd ρ g) (sec9eEnd ρ h) := by
  intro g h
  rw [commute_iff_eq, ← map_mul, ← map_mul, exp_two_comm hE g h]

private lemma sec9eEnd_sq {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type}
    [Group E] (ρ : E →* (V ≃ₗ[ZMod 3] V)) (hE : ∀ g : E, g * g = 1) :
    ∀ g : E, sec9eEnd ρ g ^ 2 = 1 := by
  intro g
  have hg : g ^ 2 = 1 := by rw [pow_two, hE g]
  rw [← map_pow, hg, map_one]

private lemma sec9e_mu_mul
    {V : Type} [AddCommGroup V] [Module (ZMod 3) V] {E : Type} [Group E]
    {f : E →* Module.End (ZMod 3) V} {n : ℕ} {b : Module.Basis (Fin n) (ZMod 3) V}
    {μ : E → Fin n → ZMod 3} (hb : ∀ g j, f g (b j) = μ g j • b j) :
    ∀ g h j, μ (g * h) j = μ g j * μ h j := by
  intro g h j
  have h1 : f (g * h) (b j) = μ (g * h) j • b j := hb (g * h) j
  have h2 : f (g * h) (b j) = (μ h j * μ g j) • b j := by
    rw [map_mul, mul_apply_eq_comp, hb, map_smul, hb, smul_smul]
  have h3 : (μ (g * h) j - μ h j * μ g j) • b j = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  have h4 : μ (g * h) j = μ h j * μ g j :=
    sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right (b.ne_zero j))
  rw [h4, mul_comm]

private lemma sec9e_symmDiff
    {E : Type} [Group E] {n : ℕ} {μ : E → Fin n → ZMod 3}
    (hμ : ∀ g j, μ g j = 1 ∨ μ g j = -1)
    (hμmul : ∀ g h j, μ (g * h) j = μ g j * μ h j) (g h : E) :
    Finset.univ.filter (fun j : Fin n => μ (g * h) j = -1) =
      symmDiff (Finset.univ.filter (fun j : Fin n => μ g j = -1))
        (Finset.univ.filter (fun j : Fin n => μ h j = -1)) := by
  ext j
  simp only [Finset.mem_symmDiff, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hμmul g h j]
  rcases hμ g j with hg | hg <;> rcases hμ h j with hh | hh <;> rw [hg, hh] <;> decide

theorem sec9e_exists_subsets {V : Type} [AddCommGroup V] [Module (ZMod 3) V]
    [FiniteDimensional (ZMod 3) V] {E : Type} [Group E] [Finite E]
    (ρ : E →* (V ≃ₗ[ZMod 3] V)) (hρ : Function.Injective ρ) (hE : ∀ g : E, g * g = 1) :
    ∃ A : E → Finset (Fin (Module.finrank (ZMod 3) V)),
      Function.Injective A ∧ (∀ g h : E, A (g * h) = symmDiff (A g) (A h)) ∧
        ∀ g : E, (A g).card = Module.finrank (ZMod 3)
          (LinearMap.range (((ρ g : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V) - 1)) := by
  classical
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  let f : E →* Module.End (ZMod 3) V := sec9eEnd ρ
  have hf : ∀ g : E, f g = ((ρ g : V ≃ₗ[ZMod 3] V) : V →ₗ[ZMod 3] V) :=
    fun g => sec9eEnd_apply ρ g
  have hcomm : ∀ i j : E, Commute (f i) (f j) := sec9eEnd_comm ρ hE
  have hsq : ∀ i : E, f i ^ 2 = 1 := sec9eEnd_sq ρ hE
  obtain ⟨b, μ, hb⟩ :=
    CFSG.GH74.Filter.exists_basis_common_eigenvectors_of_sq_eq_one h2 f hcomm hsq
  have hμ : ∀ g j, μ g j = 1 ∨ μ g j = -1 := sec9e_mu_eq_one_or_neg_one hb hsq
  have hμmul : ∀ g h j, μ (g * h) j = μ g j * μ h j := sec9e_mu_mul hb
  refine ⟨fun g => Finset.univ.filter (fun j => μ g j = -1), ?_, ?_, ?_⟩
  · exact sec9e_injective ρ hρ hf hb hμ
  · exact sec9e_symmDiff hμ hμmul
  · intro g
    rw [← hf g]
    exact sec9e_card hb hμ g

end CFSG.OddStandard.SmallF3.Omega
