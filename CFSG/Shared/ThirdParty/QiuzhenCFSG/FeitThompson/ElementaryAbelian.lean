module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.FieldTheory.Finiteness

namespace CFSG.LocalAnalysis.GorensteinLyons.SteinbergBK
open scoped IsMulCommutative commutatorElement

public theorem natCard_eq_two_pow_finrank {X : Type*} [Group X] [Finite X]
    [IsElementaryAbelian 2 X] : Nat.card X = 2 ^ Module.finrank (ZMod 2) (Additive X) := by
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Additive X)
  rw [Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at h1
  exact h1

end CFSG.LocalAnalysis.GorensteinLyons.SteinbergBK

namespace CFSG.LargeExtraspecial.DW.MaxEA
open Subgroup
open scoped IsMulCommutative
variable {G : Type*} [Group G] {A : Subgroup G} [IsElementaryAbelian 2 A]

public theorem comm_of_mem {a b : G} (ha : a ∈ A) (hb : b ∈ A) : a * b = b * a :=
  congrArg Subtype.val (mul_comm (⟨a, ha⟩ : A) ⟨b, hb⟩)

end CFSG.LargeExtraspecial.DW.MaxEA
