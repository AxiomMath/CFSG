module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Nilpotent
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.List.Attach
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SymmetricGroup

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.SpecificGroups.ZGroup`

Lemmas about notions from `Mathlib.GroupTheory.SpecificGroups.ZGroup` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem zadd_neg : ∀ x : ZMod 3, x + -x = 0 := by decide

theorem zneg_add : ∀ x : ZMod 3, -x + x = 0 := by decide

section

theorem Z2_inv_one : (1 : Multiplicative (ZMod 2))⁻¹ = 1 := by decide

theorem eq_one_of_inv_eq_self {x : Multiplicative (ZMod 3)} (h : x⁻¹ = x) : x = 1 := by
  revert x
  decide

lemma ggQ2xQD_eq_neg_of_ne : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x ≠ y → y = -x := by decide

lemma ggQ2x_eq_neg_self : ∀ x : ZMod 3, x = -x → x = 0 := by decide

lemma ggQ2x_neg_one_mul_neg : ∀ a : ZMod 3, (-1 : ZMod 3) * (-a) = a := by decide

theorem inv_ne_self_three : ∀ x : Multiplicative (ZMod 3), x ≠ 1 → x⁻¹ ≠ x := by
  decide

theorem isSolvable_SL_two {F : Type} [Field F] [Finite F]
    (hcard : Nat.card F = 2) :
    Group.IsSolvable (Matrix.SpecialLinearGroup (Fin 2) F) := by
  have : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  obtain ⟨e⟩ := TauCeti.nonempty_mulEquiv_permFinThree hF
  have : Group.IsSolvable (Equiv.Perm (Fin 3)) :=
    Equiv.Perm.isSolvable (by norm_num)
  have hGL : Group.IsSolvable (GL (Fin 2) F) :=
    Group.isSolvable_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  exact Group.isSolvable_of_isSolvable_injective
    (f := Matrix.SpecialLinearGroup.toGL) Matrix.SpecialLinearGroup.toGL_injective

theorem lieSEightSp_isSolvable_gl_of_le_one {E : Type*} [Field E] {m : ℕ} (hm : m ≤ 1) :
    Group.IsSolvable (Matrix.GeneralLinearGroup (Fin m) E) := by
  refine Group.isSolvable_of_comm fun a b => Units.ext ?_
  rw [Units.val_mul, Units.val_mul]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · exact Matrix.ext fun i => i.elim0
  · ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact mul_comm _ _

lemma lr7tl_neg_one : (-1 : ZMod 3) = 2 := by decide

theorem neg_one_zmod_two : (-1 : ZMod 2) = 1 := by decide

theorem neg_vec3 : ∀ v : Fin 3 → ZMod 2, -v = v := by
  decide

theorem neg_vec6 (ω : Fin 6 → ZMod 2) : -ω = ω := by
  funext i
  exact ZMod.neg_eq_self_mod_two (ω i)

theorem one_inv_mul :
    ∀ q : Multiplicative (ZMod 2), (1 : Multiplicative (ZMod 2))⁻¹ * q = q := by
  decide

theorem orderOf_neg_natCast_mod_three {q : ℕ} (h : q % 3 = 1) :
    orderOf (-(q : ZMod 3)) = 2 := by
  rw [← ZMod.natCast_mod, h]
  exact orderOf_eq_prime (p := 2) (by decide) (by decide)

lemma s16c11_altvec_toAdd_mul_inv (n : ℕ) (x y : Fin n → ZMod 2) (i : Fin n) :
    Multiplicative.toAdd ((Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y) i =
      - x i + y i := by
  rw [toAdd_mul, Pi.add_apply, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, Pi.neg_apply]

theorem sumZero_perm_z2_ne_z1 :
    ∀ (σ : Equiv.Perm (Fin 4)) (t d : ZMod 3),
      (fun i => ![1, -1, 0, 0] (σ i)) ≠
        fun i => t * ![1, 1, -1, -1] i + d := by
  decide

theorem sumZero_z1_nonconstant :
    ¬ ∃ d : ZMod 3, (![1, 1, -1, -1] : Fin 4 → ZMod 3) = fun _ => d := by
  decide

theorem sumZero_z2_nonconstant :
    ¬ ∃ d : ZMod 3, (![1, -1, 0, 0] : Fin 4 → ZMod 3) = fun _ => d := by
  decide

theorem sumZero_z2_swap_not_same :
    ∀ t d : ZMod 3,
      (![1, 0, -1, 0] : Fin 4 → ZMod 3) ≠
        fun i => t * ![1, -1, 0, 0] i + d := by
  decide

theorem tm_neg_eq_self {j n : ℕ} (Y : Fin j → Fin n → ZMod 2) : -Y = Y := by
  funext i b
  simp only [Pi.neg_apply]
  have h : ∀ c : ZMod 2, -c = c := by decide
  exact h _

lemma units_zmod_three (c : (ZMod 3)ˣ) :
    (c : ZMod 3) = 1 ∨ (c : ZMod 3) = -1 := by
  fin_cases c <;> decide

theorem val_neg_one_zmod3 : ((-1 : ZMod 3)).val = 2 := by decide

theorem vec_neg_self_nsbfa {k : ℕ} (x : Fin k → ZMod 2) : -x = x := by
  funext i
  have h : ∀ c : ZMod 2, -c = c := by decide
  exact h _

theorem z2_comm : ∀ a b : Multiplicative (ZMod 2), a * b * a⁻¹ * b⁻¹ = 1 := by decide

theorem z2_conj : ∀ a b : Multiplicative (ZMod 2), a * b * a⁻¹ = b := by decide

lemma zmod_mul_neg_one : ∀ k : ZMod 3, k * -1 = -k := by
  decide +kernel

theorem zmod_two_ne (a : ZMod 3) (h : a * (2 * -1) = 0) : a = 0 := by
  revert a; decide

section

variable {p : ℕ} [Fact p.Prime]

lemma neg_one_mul_neg_one : ((-1 : ZMod p) * (-1)) = 1 := by
  have h : ((-1 : ZMod p) * (-1)) = 1 * 1 := neg_mul_neg 1 1
  rwa [mul_one] at h

lemma t_inv_eq_neg {t : ZMod p} (ht : t ^ 2 = -1) : t⁻¹ = -t := by
  have h : t * (-t) = 1 := by
    calc t * -t = -(t * t) := mul_neg t t
      _ = -(-1) := by rw [← pow_two, ht]
      _ = 1 := neg_neg 1
  exact (eq_inv_of_mul_eq_one_right h).symm

end

section

variable {p : ℕ} [Fact p.Prime] {t : ZMod p}

lemma tz_ne_zero (ht : t ^ 2 = -1) : t ≠ 0 := by
  intro h
  have h0 : t ^ 2 = 0 := by rw [h]; simp
  rw [h0] at ht
  have hneg : (-1 : ZMod p) = 0 := ht.symm
  have h1 : (1 : ZMod p) = 0 := by
    have h2 := congrArg (fun x : ZMod p => x + 1) hneg
    have h3 : (-1 : ZMod p) + 1 = 0 := neg_add_cancel 1
    rw [h3, zero_add] at h2
    exact h2.symm
  exact one_ne_zero h1

end

end

end CFSG

end

namespace CFSG.StandardType.ZS
variable {p : ℕ} [Fact p.Prime]

public lemma mw_mul_sign_zmod {x y : ZMod p} (hx : x = 1 ∨ x = -1)
    (hy : y = 1 ∨ y = -1) : x * y = 1 ∨ x * y = -1 := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left; rw [hx, hy, one_mul]
  · right; rw [hx, hy]; simp only [one_mul]
  · right; rw [hx, hy]; simp only [mul_one]
  · left; rw [hx, hy]; exact neg_one_mul_neg_one

end CFSG.StandardType.ZS
