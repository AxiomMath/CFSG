module

public import CFSG.ThirdParty.QiuzhenCFSG.Theory.Character.ClassFunction
import CFSG.ThirdParty.QiuzhenCFSG.BenderGlauberman.ClassFunction
import Mathlib.RingTheory.Flat.TorsionFree

namespace CFSG.BenderGlauberman
universe u
open CFSG
open scoped BigOperators
open scoped Pointwise
open scoped TensorProduct
open Theory.Character

/-- The scalar product is linear in the first argument. -/
public theorem scalarProduct_sub_left {G : Type u} [Group G] [Fintype G]
    (φ₁ φ₂ ψ : ClassFunction G) :
    scalarProduct G (φ₁ - φ₂) ψ = scalarProduct G φ₁ ψ - scalarProduct G φ₂ ψ := by
  rw [sub_eq_add_neg, scalarProduct_add_left, scalarProduct_neg_left]
  ring

end CFSG.BenderGlauberman

namespace CFSG.BenderGlauberman
universe u
open CFSG
open scoped BigOperators
open scoped Pointwise
open scoped TensorProduct
open Theory.Character

/-- The constant-one class function is the trivial irreducible character. -/
public theorem isIrreducibleCharacter_one (G : Type u) [Group G] [Fintype G] :
    IsIrreducibleCharacter (1 : ClassFunction G) := by
  classical
  refine isIrreducibleCharacter_of_norm_one_inv ?_ ?_
  · refine ⟨1, Representation.trivial ℂ G (Fin 1 → ℂ), ?_⟩
    ext g
    simp [Representation.trivial, Representation.character]
  · unfold scalarProductInv
    have hsum : (∑ g : G, (1 : ClassFunction G) g * (1 : ClassFunction G) g⁻¹) =
        (Nat.card G : ℂ) := by
      simp [Finset.sum_const, Nat.card_eq_fintype_card]
    rw [hsum]
    have hne : (Nat.card G : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := G)).ne'
    field_simp [hne]

end CFSG.BenderGlauberman
