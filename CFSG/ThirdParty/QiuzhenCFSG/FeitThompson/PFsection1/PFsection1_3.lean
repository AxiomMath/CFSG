module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection1.PFsection1_1
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Representation.Unbundled

namespace CFSG
end CFSG
open CFSG
/-!
# Peterfalvi, Section 1, Proposition (1.3)

This file is the Lean target for `PFtest/Blueprint/section1/proposition_1_3.tex`.

Current scope discipline:

* No Lean files outside `PFtest` are imported or read.
* The book-facing conjunction has been split into public main declarations;
  theorem-local core lemmas remain private.
-/

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section1
universe u
universe v

/-! ## Basic notation for Proposition (1.3) -/

@[expose]
public def scalarProduct (G : Type*) [Finite G] (phi psi : ClassFunction G) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ g : G, phi g * star (psi g)

public def supportedOn {G : Type*} (phi : ClassFunction G) (A : Set G) : Prop :=
  ∀ g, g ∉ A → phi g = 0

public theorem supportedOn_iff
    {G : Type*} {phi : ClassFunction G} {A : Set G} :
    supportedOn phi A ↔ ∀ g, g ∉ A → phi g = 0 :=
  Iff.rfl

public def classFunctionsOn (G : Type*) (A : Set G) : Submodule ℂ (ClassFunction G) where
  carrier := {phi | supportedOn phi A}
  zero_mem' _ _ := by simp
  add_mem' hphi hpsi g hg := by simp [hphi g hg, hpsi g hg]
  smul_mem' z phi hphi g hg := by simp [hphi g hg]

public theorem mem_classFunctionsOn
    {G : Type*} {A : Set G} {phi : ClassFunction G} :
    phi ∈ classFunctionsOn G A ↔ supportedOn phi A :=
  Iff.rfl


/-! ## Small linear-algebra nodes for Proposition (1.3) -/


public lemma scalarProduct_zero_left
    {H : Type*} [Finite H] (phi : ClassFunction H) :
    scalarProduct H 0 phi = 0 := by
  simp [scalarProduct]


private lemma scalarProduct_smul_right
    {H : Type*} [Finite H] (z : ℂ) (phi psi : ClassFunction H) :
    scalarProduct H phi (z • psi) = scalarProduct H phi psi * star z := by
  calc
    scalarProduct H phi (z • psi)
        = (Nat.card H : ℂ)⁻¹ * ∑ g : H, (phi g * star (psi g)) * star z := by
            unfold scalarProduct
            congr 1
            refine Finset.sum_congr rfl ?_
            intro g hg
            simp [mul_left_comm, mul_comm]
    _ = (Nat.card H : ℂ)⁻¹ * ((∑ g : H, phi g * star (psi g)) * star z) := by
          rw [Finset.sum_mul]
    _ = scalarProduct H phi psi * star z := by
          simp [scalarProduct, mul_left_comm, mul_comm]


/-! ## Proposition (1.3) -/


end CFSG.Section1

end

namespace CFSG.Section5

public theorem scalarProduct_conjugate_left_pf53
    {G : Type*} [Finite G] (φ ψ : Section1.ClassFunction G) :
    Section1.scalarProduct G (Section1.conjugateCharacter φ) ψ =
      star (Section1.scalarProduct G φ (Section1.conjugateCharacter ψ)) := by
  simp [Section1.scalarProduct, Section1.conjugateCharacter]

end CFSG.Section5

namespace CFSG.Section7

/-- Peterfalvi `(7.3)`. -/


public theorem scalarProduct_add_right_pf72
    {G : Type*} [Group G] [Finite G]
    (φ ψ η : Section1.ClassFunction G) :
    Section1.scalarProduct G φ (ψ + η) =
      Section1.scalarProduct G φ ψ + Section1.scalarProduct G φ η := by
  simp [Section1.scalarProduct, mul_add, Finset.sum_add_distrib]

end CFSG.Section7

namespace CFSG.Section12
universe u

/-- Right subtraction formula for the class-function scalar product. -/
public theorem scalarProduct_sub_right_pf12
    {G : Type u} [Group G] [Finite G]
    (φ ψ₁ ψ₂ : Section1.ClassFunction G) :
    Section1.scalarProduct G φ (ψ₁ - ψ₂) =
      Section1.scalarProduct G φ ψ₁ - Section1.scalarProduct G φ ψ₂ := by
  unfold Section1.scalarProduct
  simp [sub_eq_add_neg, Finset.sum_add_distrib, mul_add]

end CFSG.Section12

namespace CFSG.Section3

public theorem sp_add_right
    {H : Type*} [Finite H] (φ ψ η : Section1.ClassFunction H) :
    Section1.scalarProduct H φ (ψ + η) =
      Section1.scalarProduct H φ ψ + Section1.scalarProduct H φ η := by
  simp [Section1.scalarProduct, mul_add, Finset.sum_add_distrib]

end CFSG.Section3
