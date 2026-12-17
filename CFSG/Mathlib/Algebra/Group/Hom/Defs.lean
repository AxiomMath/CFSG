module

public import Mathlib.Algebra.Group.Hom.Defs
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Hom.Defs`

Lemmas about notions from `Mathlib.Algebra.Group.Hom.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem getD_map_hom {G K : Type*} [Monoid G] [Monoid K] (f : G →* K) (l : List G) (i : ℕ) :
    (l.map f).getD i 1 = f (l.getD i 1) := by
  by_cases hi : i < l.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · simp [List.getD_eq_getElem?_getD, hi, map_one]

theorem heis_end_mul_apply {M : Type*} [AddCommGroup M] (f g : AddMonoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl

section

theorem kgLangCLinAux_prod_range_cyclic {M : Type*} [Monoid M] {p : ℕ} (hp : 0 < p)
    (S : Monoid.End M) (hS : S ^ p = 1) (f : ℕ → M) (hf : ∀ i, f (i+1) = S (f i))
    (hcomm : ∀ i, f i * f 0 = f 0 * f i) :
    ((List.range p).map (fun i => f (i+1))).prod = ((List.range p).map f).prod := by
  have hfp : f p = f 0 := by
    have h : ∀ i, f i = (S ^ i) (f 0) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih => rw [hf, ih, pow_succ']; rfl
    rw [h p, hS]
    rfl
  have hcomm0 : ∀ l : List ℕ, (∀ i ∈ l, f i * f 0 = f 0 * f i) →
      (l.map f).prod * f 0 = f 0 * (l.map f).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
        intro hl
        have hi : f i * f 0 = f 0 * f i := hl i List.mem_cons_self
        have hl' : ∀ j ∈ l, f j * f 0 = f 0 * f j :=
          fun j hj => hl j (List.mem_cons_of_mem i hj)
        simp only [List.map_cons, List.prod_cons]
        calc (f i * (l.map f).prod) * f 0
            = f i * ((l.map f).prod * f 0) := by rw [mul_assoc]
          _ = f i * (f 0 * (l.map f).prod) := by rw [ih hl']
          _ = (f i * f 0) * (l.map f).prod := by rw [mul_assoc]
          _ = (f 0 * f i) * (l.map f).prod := by rw [hi]
          _ = f 0 * (f i * (l.map f).prod) := by rw [mul_assoc]
  have hC : ((List.range (p - 1)).map (fun i => f (i+1))).prod * f 0 =
      f 0 * ((List.range (p - 1)).map (fun i => f (i+1))).prod := by
    have h := hcomm0 ((List.range (p - 1)).map (fun i => i+1)) (fun i _ => hcomm i)
    rwa [List.map_map] at h
  have hp1 : p = (p - 1) + 1 := (Nat.succ_pred_eq_of_pos hp).symm
  have hA : ((List.range p).map (fun i => f (i+1))).prod =
      ((List.range (p - 1)).map (fun i => f (i+1))).prod * f p := by
    conv_lhs => rw [hp1]
    rw [List.prod_range_succ, show p - 1 + 1 = p by omega]
  have hB : ((List.range p).map f).prod =
      f 0 * ((List.range (p - 1)).map (fun i => f (i+1))).prod := by
    conv_lhs => rw [hp1]
    rw [List.prod_range_succ']
  rw [hA, hB, hfp]
  exact hC

end

end CFSG
