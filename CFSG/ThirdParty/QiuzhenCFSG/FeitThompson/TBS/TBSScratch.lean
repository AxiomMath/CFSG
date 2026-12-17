module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Gorenstein.Chapter8_2
import CFSG.Mathlib.GroupTheory.Commutator.Basic

namespace CFSG
end CFSG
open CFSG

universe u

namespace CFSG.TBSScratch

open scoped commutatorElement IsMulCommutative

structure Baer (r : ℕ) (G : Type u) where
  val : G

instance {r : ℕ} {G : Type u} : CoeOut (Baer r G) G where
  coe x := x.val

@[simp] theorem Baer.ext_iff {r : ℕ} {G : Type u} {x y : Baer r G} :
    x = y ↔ x.val = y.val := by
  constructor
  · intro h
    cases h
    rfl
  · intro h
    cases x
    cases y
    simp at h
    simp [h]

def baerMul {r : ℕ} {G : Type u} [Group G] (x y : Baer r G) : Baer r G :=
  ⟨x.val * y.val * ⁅y.val, x.val⁆ ^ r⟩

def baerOne {r : ℕ} {G : Type u} [One G] : Baer r G := ⟨1⟩

def baerInv {r : ℕ} {G : Type u} [Inv G] (x : Baer r G) : Baer r G := ⟨x.val⁻¹⟩

instance {r : ℕ} {G : Type u} [Group G] : Mul (Baer r G) where
  mul := baerMul

instance {r : ℕ} {G : Type u} [One G] : One (Baer r G) where
  one := baerOne

instance {r : ℕ} {G : Type u} [Inv G] : Inv (Baer r G) where
  inv := baerInv

@[simp] theorem baer_coe_mul {r : ℕ} {G : Type u} [Group G] (x y : Baer r G) :
    ((x * y : Baer r G) : G) = (x : G) * (y : G) * ⁅(y : G), (x : G)⁆ ^ r := rfl

@[simp] theorem baer_coe_one {r : ℕ} {G : Type u} [One G] :
    ((1 : Baer r G) : G) = (1 : G) := rfl

@[simp] theorem baer_coe_inv {r : ℕ} {G : Type u} [Inv G] (x : Baer r G) :
    ((x⁻¹ : Baer r G) : G) = ((x : G)⁻¹ : G) := rfl



def baerEquiv {G : Type u} {r : ℕ} : Baer r G ≃ G where
  toFun x := x.val
  invFun g := ⟨g⟩
  left_inv x := by cases x; rfl
  right_inv g := rfl

instance baerFinite {G : Type u} [Finite G] {r : ℕ} : Finite (Baer r G) :=
  Finite.of_equiv G (baerEquiv (G := G) (r := r)).symm



end CFSG.TBSScratch
