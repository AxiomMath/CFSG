module

public import CFSG.Open.FischerThreeTranspositionMilestoneDefs
public import CFSG.Open.Defs

public section

namespace CFSG.OddTranspositions.PartThree

open Matrix

@[expose] def fiveForm (n : ℕ) (ε : Bool) (x y : Fin (n + 1) → ZMod 5) : ZMod 5 :=
  ∑ i : Fin n, x i.castSucc * y i.castSucc -
    (if ε then 1 else 2) * (x (Fin.last n) * y (Fin.last n))

@[expose] def fiveReflections (n : ℕ) (ε π : Bool) : Set (GL (Fin (n + 1)) (ZMod 5)) :=
  {g | ∃ v, fiveForm n ε v v ≠ 0 ∧ (IsSquare (fiveForm n ε v v) ↔ π = true) ∧
    ∀ x, (g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 5)) *ᵥ x =
      x - (2 * fiveForm n ε x v * (fiveForm n ε v v)⁻¹) • v}

@[expose] def fiveReflectionGroup (n : ℕ) (ε π : Bool) : Subgroup (GL (Fin (n + 1)) (ZMod 5)) :=
  Subgroup.closure (fiveReflections n ε π)

@[expose] def IsFiveReflectionModel (n : ℕ) (ε π : Bool) {G : Type*} [Group G] (D : Set G) :
    Prop :=
  CFSG.Open.fischerCentralQuotientModel D (fiveReflectionGroup n ε π) (fiveReflections n ε π)

end CFSG.OddTranspositions.PartThree

end

namespace CFSG.OddTranspositions.PartThree

public theorem _root_.CFSG.OddTranspositions.PartThree.fiveForm_add_left' (k : ℕ) (ε : Bool) (x x' y : Fin (k + 1) → ZMod 5) :
    fiveForm k ε (x + x') y = fiveForm k ε x y + fiveForm k ε x' y := by
  simp only [fiveForm, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

end CFSG.OddTranspositions.PartThree

namespace CFSG.KC.PlusRealizeK
open CFSG.OddTranspositions.PartThree

public theorem form_eq (x y : Fin 4 → ZMod 5) :
    fiveForm 3 true x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 - x 3 * y 3 := by
  simp only [fiveForm, Fin.sum_univ_three, ↓reduceIte, one_mul]
  rfl

end CFSG.KC.PlusRealizeK

namespace CFSG.OddTranspositions.PartThree

public theorem _root_.CFSG.OddTranspositions.PartThree.fiveForm_neg_right' (n : ℕ) (ε : Bool) (x y : Fin (n + 1) → ZMod 5) :
    fiveForm n ε x (-y) = -fiveForm n ε x y := by
  simp only [fiveForm, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

end CFSG.OddTranspositions.PartThree
