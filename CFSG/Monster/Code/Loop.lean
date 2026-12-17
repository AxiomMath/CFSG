module

public import CFSG.Monster.Code.Basis
public import Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.Monster.Code

@[expose] def supp (d : Fin 24 → ZMod 2) : Finset (Fin 24) := Finset.univ.filter (d · ≠ 0)

@[expose] def P (d : Fin 24 → ZMod 2) : ZMod 2 := ((hammingNorm d / 4 : ℕ) : ZMod 2)

@[expose] def K (d e : Fin 24 → ZMod 2) : ZMod 2 := (((supp d ∩ supp e).card / 2 : ℕ) : ZMod 2)

@[expose] def A (d e f : Fin 24 → ZMod 2) : ZMod 2 := ((supp d ∩ supp e ∩ supp f).card : ZMod 2)

@[expose] def β (i j : Fin 12) : ZMod 2 :=
  if i < j then 0 else if i = j then P (B i) else K (B i) (B j)

@[expose] def θc (μ ν : Fin 12 → ZMod 2) : ZMod 2 :=
  ∑ i, ∑ j, μ i * ν j * β i j +
    ∑ i, ∑ j, ∑ k, if i < j then μ i * μ j * ν k * A (B i) (B j) (B k) else 0

@[expose] noncomputable def θ (d e : C) : ZMod 2 := θc (basisC.repr d) (basisC.repr e)

@[ext] structure Parker where
  code : C
  sign : ZMod 2

namespace Parker

@[expose] def equivProd : Parker ≃ C × ZMod 2 where
  toFun x := (x.code, x.sign)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite Parker := Finite.of_equiv _ equivProd.symm

noncomputable instance : Mul Parker :=
  ⟨fun x y => ⟨x.code + y.code, x.sign + y.sign + θ x.code y.code⟩⟩

instance : One Parker := ⟨⟨0, 0⟩⟩

@[expose] def negOne : Parker := ⟨0, 1⟩

@[expose] def omega : Parker := ⟨⟨Ω, Ω_mem_C⟩, 0⟩

@[expose] def negOmega : Parker := ⟨⟨Ω, Ω_mem_C⟩, 1⟩

theorem mul_def (x y : Parker) :
    x * y = ⟨x.code + y.code, x.sign + y.sign + θ x.code y.code⟩ := rfl

@[simp] theorem mul_code (x y : Parker) : (x * y).code = x.code + y.code := rfl

@[simp] theorem mul_sign (x y : Parker) : (x * y).sign = x.sign + y.sign + θ x.code y.code := rfl

theorem one_def : (1 : Parker) = ⟨0, 0⟩ := rfl

@[simp] theorem one_code : (1 : Parker).code = 0 := rfl

@[simp] theorem one_sign : (1 : Parker).sign = 0 := rfl

end Parker

end CFSG.Monster.Code

end

namespace CFSG

public theorem ggQTUca_pow_add {K : Type} [Field K] {ω : Kˣ}
    (hω : orderOf ω = 3) (a b : ZMod 3) :
    ω ^ (a + b).val = ω ^ a.val * ω ^ b.val := by
  have hcong : (a + b).val ≡ a.val + b.val [MOD 3] := by
    rw [ZMod.val_add]
    exact Nat.mod_modEq _ _
  have h1 : ω ^ (a + b).val = ω ^ (a.val + b.val) := by
    rw [pow_eq_pow_iff_modEq, hω]
    exact hcong
  rw [h1, pow_add]

end CFSG

namespace CFSG.StandardType
variable {p : ℕ}

public lemma _root_.CFSG.StandardType.chi_ofAdd_one_ne_one [Fact p.Prime] :
    (Multiplicative.ofAdd (1 : ZMod p) : Multiplicative (ZMod p)) ≠ 1 := by
  intro h
  have h' : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective h
  exact (one_ne_zero : (1 : ZMod p) ≠ 0) h'

end CFSG.StandardType

namespace CFSG.StandardType

public lemma twd_ofAdd_one_cube :
    (Multiplicative.ofAdd (1 : ZMod 3) : Multiplicative (ZMod 3)) ^ 3 = 1 := by
  decide

end CFSG.StandardType

namespace CFSG.StandardType.ZS

public lemma neg_one_ne_one_units {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (-1 : (ZMod p)ˣ) ≠ 1 := by
  have h2p : Fact (2 < p) :=
    ⟨lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)⟩
  intro h
  exact @ZMod.neg_one_ne_one p h2p (congrArg Units.val h)

end CFSG.StandardType.ZS

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82.Case811Sylow

public lemma ofAdd_pow_three {n : ℕ} (v : Fin n → ZMod 3) :
    (Multiplicative.ofAdd v : Multiplicative (Fin n → ZMod 3)) ^ 3 = 1 := by
  rw [← ofAdd_nsmul]
  have hzero : (3 : ℕ) • v = 0 := by
    funext i
    rw [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
    have h3 : (↑(3 : ℕ) : ZMod 3) = 0 := by rfl
    rw [h3, zero_mul]
  rw [hzero, ofAdd_zero]

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82.Case811Sylow

namespace CFSG.RankThree.PartTwo.Sec4.Ronan430L3

public theorem ofAdd_one_ne_one : Multiplicative.ofAdd (1 : ZMod 3) ≠ 1 := by decide

end CFSG.RankThree.PartTwo.Sec4.Ronan430L3
