module

public import CFSG.Monster.Code.Basis
public import Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.Monster.Code

@[expose] def permWord (p : Equiv.Perm (Fin 24)) (x : Fin 24 → ZMod 2) : Fin 24 → ZMod 2 :=
  x ∘ ⇑p⁻¹

theorem permWord_apply (p : Equiv.Perm (Fin 24)) (x : Fin 24 → ZMod 2) (i : Fin 24) :
    permWord p x (p i) = x i := by
  simp [permWord]

theorem permWord_mul (p q : Equiv.Perm (Fin 24)) (x : Fin 24 → ZMod 2) :
    permWord (q * p) x = permWord q (permWord p x) := by
  funext i
  simp [permWord, mul_inv_rev]

@[expose] def AutPerm : Subgroup (Equiv.Perm (Fin 24)) where
  carrier := {p | ∀ x : Fin 24 → ZMod 2, x ∈ C ↔ x ∘ ⇑p ∈ C}
  mul_mem' {p q} hp hq x := by
    rw [hp x, hq (x ∘ ⇑p)]
    rfl
  one_mem' x := by
    rfl
  inv_mem' {p} hp x := by
    rw [hp (x ∘ ⇑p⁻¹)]
    simp [Function.comp_assoc]

theorem mem_AutPerm_iff {p : Equiv.Perm (Fin 24)} :
    p ∈ AutPerm ↔ ∀ x : Fin 24 → ZMod 2, x ∈ C ↔ x ∘ ⇑p ∈ C := Iff.rfl

theorem mem_AutPerm_iff_permWord {p : Equiv.Perm (Fin 24)} :
    p ∈ AutPerm ↔ ∀ x : Fin 24 → ZMod 2, x ∈ C ↔ permWord p x ∈ C := by
  rw [← AutPerm.inv_mem_iff]
  rfl

theorem comp_mem_of_mem_AutPerm {p : Equiv.Perm (Fin 24)} (hp : p ∈ AutPerm)
    {x : Fin 24 → ZMod 2} (hx : x ∈ C) : x ∘ ⇑p ∈ C :=
  (hp x).1 hx

theorem permWord_mem_of_mem_AutPerm {p : Equiv.Perm (Fin 24)} (hp : p ∈ AutPerm)
    {x : Fin 24 → ZMod 2} (hx : x ∈ C) : permWord p x ∈ C :=
  (mem_AutPerm_iff_permWord.1 hp x).1 hx

theorem hammingNorm_comp_perm (x : Fin 24 → ZMod 2) (p : Equiv.Perm (Fin 24)) :
    hammingNorm (x ∘ ⇑p) = hammingNorm x := by
  rw [hammingNorm_eq_sum_val, hammingNorm_eq_sum_val]
  exact Equiv.sum_comp p fun i => (x i).val

private theorem comp_mem_of_basis {p : Equiv.Perm (Fin 24)} (h : ∀ i, B i ∘ ⇑p ∈ C)
    {x : Fin 24 → ZMod 2} (hx : x ∈ C) : x ∘ ⇑p ∈ C := by
  rw [eq_comb_of_mem_C hx]
  have e : (∑ i, ψ x i • B i) ∘ ⇑p = ∑ i, ψ x i • (B i ∘ ⇑p) := by
    funext j
    simp [Finset.sum_apply]
  rw [e]
  exact C.sum_mem fun i _ => C.smul_mem _ (h i)

theorem mem_AutPerm_of_basis {p : Equiv.Perm (Fin 24)} (h : ∀ i, B i ∘ ⇑p ∈ C)
    (h' : ∀ i, B i ∘ ⇑p⁻¹ ∈ C) : p ∈ AutPerm := by
  intro x
  refine ⟨comp_mem_of_basis h, fun hx => ?_⟩
  have := comp_mem_of_basis h' hx
  rwa [Function.comp_assoc, show ⇑p ∘ ⇑p⁻¹ = id from by funext i; simp,
    Function.comp_id] at this

end CFSG.Monster.Code

end

namespace CFSG.Quasithin.H13.CZL32

public theorem _root_.CFSG.Quasithin.SzC4.zmod2_eq_one_of_mul_eq_one : ∀ a b : ZMod 2, a * b = 1 → a = 1 := by decide

end CFSG.Quasithin.H13.CZL32

namespace CFSG.Monster.Visible
open CFSG.Monster
open CFSG.Monster.Code

public theorem dotProduct_permWord (p : Equiv.Perm (Fin 24)) (x y : Fin 24 → ZMod 2) :
    permWord p x ⬝ᵥ permWord p y = x ⬝ᵥ y :=
  Equiv.sum_comp p⁻¹ fun i => x i * y i

end CFSG.Monster.Visible

namespace CFSG.EvenSporadicStandard.TwoCo1.Co0Cls
open CFSG.Monster
open CFSG.Monster.Code

public theorem bvec_oct (j : Fin 24) : bvec 24 255 j = if (j : ℕ) < 8 then 1 else 0 := by
  revert j
  decide

end CFSG.EvenSporadicStandard.TwoCo1.Co0Cls

namespace CFSG.Monster.Visible
open CFSG.Monster
open CFSG.Monster.Code

public theorem permWord_Ω (p : Equiv.Perm (Fin 24)) : permWord p Ω = Ω := rfl

end CFSG.Monster.Visible

namespace CFSG.Quasithin.C48Pf.FMod
variable {W : Type*} [CommGroup W]

public theorem pow_val_add {z : W} (hz2 : z ^ 2 = 1) (a b : ZMod 2) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
  · simp
  · simp
  · simp
  · show z ^ (0 : ℕ) = z ^ 1 * z ^ 1
    rw [← pow_add, hz2, pow_zero]

end CFSG.Quasithin.C48Pf.FMod

namespace CFSG.Quasithin.Vol2.Ch10.SecD.C10P06

public theorem zmod_two_eq_of_add {x y : ZMod 2} (h : x + y = 0) : x = y := by
  revert x y
  decide

end CFSG.Quasithin.Vol2.Ch10.SecD.C10P06

namespace CFSG.Quasithin.H13.A6

public theorem zmod2_eq_of_add_eq_zero : ∀ s t : ZMod 2, s + t = 0 → s = t := by
  decide

end CFSG.Quasithin.H13.A6

namespace CFSG.Quasithin.B42Ln
open Matrix

public theorem vecMulVec_mulVec_eq (v φ x : Fin 5 → ZMod 2) :
    vecMulVec v φ *ᵥ x = (φ ⬝ᵥ x) • v := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

end CFSG.Quasithin.B42Ln

namespace CFSG.Quasithin.B45Mat.M12
open CFSG.Quasithin
open Matrix
open CFSG.Monster.Code (bvec bvec_apply)

public theorem bvec_two_pow (n : ℕ) (j : Fin n) : bvec n (2 ^ (j : ℕ)) = Pi.single j 1 := by
  funext i
  rw [bvec_apply, Nat.testBit_two_pow, Pi.single_apply]
  by_cases h : i = j
  · subst h
    simp
  · have : (j : ℕ) ≠ i := fun h' => h (Fin.ext h'.symm)
    simp [h, this]

end CFSG.Quasithin.B45Mat.M12
