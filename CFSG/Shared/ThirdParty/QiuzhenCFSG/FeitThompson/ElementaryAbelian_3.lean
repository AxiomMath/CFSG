module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Pi
import CFSG.Mathlib.Data.Sym.NatCard

namespace CFSG.StandardType
open CFSG
open scoped IsMulCommutative

public theorem eps_sum {G H : Type} [Group G] [Group H] {n : ℕ} {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} [CFSG.IsElementaryAbelian p ↥Bs] (ε : ↥Bs →* H)
    {ι₀ : Multiplicative (Fin n → ZMod p) →* H}
    (coordL : Additive ↥Bs →ₗ[ZMod p] (Fin n → ZMod p))
    (hcoord : ∀ v, ι₀ (Multiplicative.ofAdd (coordL v)) = ε (Additive.toMul v))
    (bk : Fin n → ↥Bs) (hbk : ∀ j, coordL (Additive.ofMul (bk j)) = Pi.single j 1)
    (c : Fin n → ZMod p) :
    ε (Additive.toMul (∑ j, c j • (Additive.ofMul (bk j) : Additive ↥Bs))) =
      ι₀ (Multiplicative.ofAdd c) := by
  have h1 : coordL (∑ j, c j • (Additive.ofMul (bk j) : Additive ↥Bs)) = c := by
    rw [map_sum]
    simp only [map_smul, hbk]
    exact f4fr_sum_single n c
  rw [← hcoord, h1]

end CFSG.StandardType
