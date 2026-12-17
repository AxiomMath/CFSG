module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.SimpleRing.Principal
public import Init.Data.Zero
public import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.AffineSpace.MidpointZero`

Lemmas about notions from `Mathlib.LinearAlgebra.AffineSpace.MidpointZero` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem ringAut_fix_of_pow_eq_one {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    {σ : F ≃+* F} (hσ : σ ^ p = 1) {x : F} (hx : x ^ p = 1) : σ x = x := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hx1 : x = 1
  · rw [hx1, map_one]
  have hprim : IsPrimitiveRoot x p := orderOf_eq_prime hx hx1 ▸ IsPrimitiveRoot.orderOf x
  have hσx : (σ x) ^ p = 1 := by rw [← map_pow, hx, map_one]
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hσx
  have hiter : ∀ k : ℕ, (σ ^ k) x = x ^ (i ^ k) := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, pow_one, RingAut.one_apply]
    | succ k ih => rw [pow_succ', RingAut.mul_apply, ih, map_pow, ← hi, ← pow_mul, pow_succ']
  have key : ∀ a b : ℕ, a % p = b % p → x ^ a = x ^ b := fun a b h => by
    rw [← Nat.mod_add_div a p, ← Nat.mod_add_div b p, pow_add, pow_add, pow_mul, pow_mul, hx,
      one_pow, one_pow, h]
  have hferm : (i ^ p) % p = i % p := by
    have h1 := ZMod.pow_card (i : ZMod p)
    rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff'] at h1
    exact h1
  calc σ x = x ^ i := hi.symm
    _ = x ^ (i ^ p) := key _ _ hferm.symm
    _ = (σ ^ p) x := (hiter p).symm
    _ = x := by rw [hσ, RingAut.one_apply]

section

open Polynomial
variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

theorem bilin_symm [CharP F 2] (B : LinearMap.BilinForm F V) (halt : ∀ x, B x x = 0) (x y : V) :
    B y x = B x y := by
  have h := halt (x + y)
  simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
  have h' : B y x = -B x y := by linear_combination h
  rw [h']
  exact CharTwo.neg_eq (B x y)

end

section

variable {K : Type} [Field K]

theorem ringEquiv_fixes_rootsOfUnity {p : ℕ} (hp : p.Prime) {φ : K ≃+* K} (hφ : φ ^ p = 1)
    {ζ : K} (hζ : ζ ^ p = 1) : φ ζ = ζ := by
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h1 : ζ = 1
  · rw [h1, map_one]
  have hord : orderOf ζ = p := orderOf_eq_prime hζ h1
  have hprim : IsPrimitiveRoot ζ p := hord ▸ IsPrimitiveRoot.orderOf ζ
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one (ξ := φ ζ) (by rw [← map_pow, hζ, map_one])
  have hk : ∀ k : ℕ, (φ ^ k) ζ = ζ ^ i ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, pow_one]; rfl
    | succ k ih =>
      rw [pow_succ', RingAut.mul_apply, ih, map_pow, ← hi, ← pow_mul, pow_succ', mul_comm]
  have h2 : ζ ^ i ^ p = ζ ^ i := by
    have h3 : ((i ^ p : ℕ) : ZMod p) = ((i : ℕ) : ZMod p) := by
      push_cast
      exact ZMod.pow_card _
    have h4 : i ^ p % p = i % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h3
    rw [← pow_mod_orderOf ζ (i ^ p), ← pow_mod_orderOf ζ i, hord, h4]
  have h4 := hk p
  rw [hφ, h2] at h4
  rw [← hi]
  exact h4.symm

end

section

theorem sec8_dimCount_of_K_symm {F V : Type} [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (B : LinearMap.BilinForm F V) (halt : ∀ x, B x x = 0) (x y : V) : B x y = B y x :=
  (CharTwo.neg_eq (B x y)).symm.trans ((show B.IsAlt from halt).neg_eq x y)

end

end CFSG
