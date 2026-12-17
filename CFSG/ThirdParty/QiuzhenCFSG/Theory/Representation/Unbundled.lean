module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Character

namespace CFSG
end CFSG
open CFSG

/-!
# Lightweight unbundled representation API

This file collects the `Representation`-level character and invariant facts
needed by `PFsection1_*`, without importing `FDRep`, `Rep`, or the categorical
character/invariant files.
-/

@[expose] public section

noncomputable section

open MonoidAlgebra
open Module

open scoped BigOperators

namespace CFSG.Theory.Representation

open _root_.Representation

section TracePi

public theorem trace_pi_map_perm {R : Type*} [Field R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Type*} [AddCommGroup M] [Module R M]
    (b : Basis κ R M) (e : ι → ι) (L : ι → M →ₗ[R] M)
    (T : (ι → M) →ₗ[R] (ι → M))
    (hT : ∀ x i, T x i = L i (x (e i))) :
    LinearMap.trace R (ι → M) T =
      ∑ i : ι, if e i = i then LinearMap.trace R M (L i) else 0 := by
  classical
  let B : Basis (Σ _ : ι, κ) R (ι → M) := Pi.basis (fun _ : ι => b)
  rw [LinearMap.trace_eq_matrix_trace R B T]
  simp only [Matrix.trace]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro i hi
  by_cases h : e i = i
  · rw [ite_eq_left h]
    rw [LinearMap.trace_eq_matrix_trace R b (L i)]
    simp only [Matrix.trace]
    refine Finset.sum_congr rfl ?_
    intro a ha
    change (LinearMap.toMatrix B B T) ⟨i, a⟩ ⟨i, a⟩ =
      (LinearMap.toMatrix b b (L i)) a a
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    simp [B, hT]
    rw [h]
    simp
  · rw [ite_eq_right h]
    rw [Finset.sum_eq_zero]
    intro a ha
    change (LinearMap.toMatrix B B T) ⟨i, a⟩ ⟨i, a⟩ = 0
    rw [LinearMap.toMatrix_apply]
    have hne : i ≠ e i := fun hi => h hi.symm
    simp [B, hT, hne]


end TracePi

end CFSG.Theory.Representation

end

section
open _root_.Representation
open Module
open scoped DirectSum
open scoped BigOperators
open scoped TensorProduct
open scoped MonoidAlgebra
open scoped Function
open scoped commutatorElement

public theorem CFSG.equiv_of_irreducible_char_eq
    {G : Type*} [Group G] [Finite G]
    {F : Type*} [Field F] [IsAlgClosed F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {ρ : Representation F G V} {σ : Representation F G W}
    [IsIrreducible ρ] [IsIrreducible σ]
    (hc : ¬ ringChar F ∣ Nat.card G)
    (hchar : ρ.character = σ.character) :
    Nonempty (Equiv σ ρ) := by
  let : Fintype G := Fintype.ofFinite G
  have hcard_ne_zero : (Nat.card G : F) ≠ 0 := by
    intro hzero
    exact hc ((ringChar.spec F (Nat.card G)).1 hzero)
  let : Invertible (Nat.card G : F) := invertibleOfNonzero hcard_ne_zero
  by_cases hE : Nonempty (Equiv σ ρ)
  · exact hE
  · have horth := Representation.char_orthonormal (ρ := ρ) (σ := σ)
    have hself := Representation.char_orthonormal (ρ := ρ) (σ := ρ)
    rw [hchar] at horth
    have horth' :
        (Nat.card G : F)⁻¹ * ∑ g : G, ρ.character g * ρ.character g⁻¹ = (0 : F) := by
      have horthσ :
          (Nat.card G : F)⁻¹ * ∑ g : G, σ.character g * σ.character g⁻¹ = (0 : F) := by
        simpa [hE] using horth
      simpa [hchar] using horthσ
    have hself' :
        (Nat.card G : F)⁻¹ * ∑ g : G, ρ.character g * ρ.character g⁻¹ = (1 : F) := by
      simpa [show Nonempty (Equiv ρ ρ) from ⟨Representation.Equiv.refl ρ⟩] using hself
    exact False.elim (zero_ne_one (horth'.symm.trans hself'))

end
