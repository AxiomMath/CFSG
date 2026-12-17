module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Init.Classical
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Int.Basic
public import Init.Data.Int.DivMod.Lemmas
public import Init.Data.Int.Lemmas
public import Init.Data.Int.Order
public import Init.Data.List.Basic
public import Init.Data.List.FinRange
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.Omega.Coeffs
public import Init.Omega.Constraint
public import Init.Omega.Int
public import Init.Omega.LinearCombo
public import Init.Omega.Logic
public import Init.PropLemmas
public import Init.SimpLemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Coxeter.Matrix

/-!
# Supplementary lemmas for `Mathlib.LinearAlgebra.Matrix.Cartan.Basic`

Lemmas about notions from `Mathlib.LinearAlgebra.Matrix.Cartan.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

/-! Mathlib's `CartanMatrix.D n` numbers the nodes so that `0, 1` are the fork leaves joined to
`2`, and `2, 3, …, n - 1` is a path. The lemmas below are about the Bourbaki-numbered matrix
`(CartanMatrix.D n).submatrix Fin.rev Fin.rev`: the path `0, 1, …, n - 3`, with the fork leaves
`n - 2` and `n - 1` both joined to `n - 3`. -/

/-- `CartanMatrix.D` at reversed indices, i.e. in Bourbaki's numbering of the nodes. -/
theorem D_rev_rev_apply (m : ℕ) (i j : Fin m) : CartanMatrix.D m i.rev j.rev =
    if i.val = j.val then 2 else if m ≤ 2 then 0
    else if i.val + 1 = j.val ∧ j.val + 2 < m then -1
    else if j.val + 1 = i.val ∧ i.val + 2 < m then -1
    else if i.val + 3 = m ∧ (j.val + 2 = m ∨ j.val + 1 = m) then -1
    else if j.val + 3 = m ∧ (i.val + 2 = m ∨ i.val + 1 = m) then -1 else 0 := by
  have := i.isLt
  have := j.isLt
  simp only [CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_rev]
  split_ifs <;> omega

/-- The Bourbaki-numbered type `D` Cartan matrix. -/
theorem D_apply' (m : ℕ) (i j : Fin m) : (CartanMatrix.D m).submatrix Fin.rev Fin.rev i j =
    if i.val = j.val then 2 else if m ≤ 2 then 0
    else if i.val + 1 = j.val ∧ j.val + 2 < m then -1
    else if j.val + 1 = i.val ∧ i.val + 2 < m then -1
    else if i.val + 3 = m ∧ (j.val + 2 = m ∨ j.val + 1 = m) then -1
    else if j.val + 3 = m ∧ (i.val + 2 = m ∨ i.val + 1 = m) then -1 else 0 :=
  D_rev_rev_apply m i j

theorem pks_cartanA_entry (m : ℕ) (i j : Fin m) :
    CartanMatrix.A m i j =
      if i = j then 2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0 :=
  rfl

section

theorem A_apply_of_adj (n : ℕ) {i j : Fin n}
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) (hne : i ≠ j) :
    CartanMatrix.A n i j = -1 := by
  simp only [CartanMatrix.A, Matrix.of_apply]
  rw [ite_eq_right hne, ite_eq_left h]

theorem A_eq_neg_one_iff {n : ℕ} (i j : Fin n) :
    CartanMatrix.A n i j = -1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [CartanMatrix.A, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl]
    exact ⟨fun h => absurd h (by norm_num), fun h => by
      rcases h with h | h <;> omega⟩
  · rw [ite_eq_right hij]
    by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · rw [ite_eq_left h]
      exact ⟨fun _ => h, fun _ => rfl⟩
    · rw [ite_eq_right h]
      exact ⟨fun hh => absurd hh (by norm_num), fun hh => absurd hh h⟩

lemma D_symm (m : ℕ) (i j : Fin m) :
    CartanMatrix.D m i j = CartanMatrix.D m j i :=
  congrFun (congrFun (CartanMatrix.D_transpose m).symm i) j

lemma cartanA_symm (n : ℕ) (i j : Fin n) : CartanMatrix.A n i j = CartanMatrix.A n j i := by
  simp only [CartanMatrix.A, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    by_cases h : (i.val + 1 = j.val ∨ j.val + 1 = i.val)
    · rw [ite_eq_left h, ite_eq_left (h.elim Or.inr Or.inl)]
    · rw [ite_eq_right h, ite_eq_right (fun hh => h (hh.elim Or.inr Or.inl))]

theorem cartanD_ne_zero (n : ℕ) {u v : Fin n} (h : u ≠ v) :
    (CartanMatrix.D n).submatrix Fin.rev Fin.rev u v ≠ 0 ↔ ( (u.val + 1 = v.val ∧ v.val + 2 < n) ∨
      (v.val + 1 = u.val ∧ u.val + 2 < n) ∨
      (u.val + 3 = n ∧ (v.val + 2 = n ∨ v.val + 1 = n)) ∨
      (v.val + 3 = n ∧ (u.val + 2 = n ∨ u.val + 1 = n)) ) := by
  have hz : (CartanMatrix.D n).submatrix Fin.rev Fin.rev u v = 0 ↔
      ¬( (u.val + 1 = v.val ∧ v.val + 2 < n) ∨
      (v.val + 1 = u.val ∧ u.val + 2 < n) ∨
      (u.val + 3 = n ∧ (v.val + 2 = n ∨ v.val + 1 = n)) ∨
      (v.val + 3 = n ∧ (u.val + 2 = n ∨ u.val + 1 = n)) ) := by
    rw [D_apply', ite_eq_right (fun e => h (Fin.ext e))]
    by_cases hn : n ≤ 2
    · rw [ite_eq_left hn]
      have hAll : ¬( (u.val + 1 = v.val ∧ v.val + 2 < n) ∨
          (v.val + 1 = u.val ∧ u.val + 2 < n) ∨
          (u.val + 3 = n ∧ (v.val + 2 = n ∨ v.val + 1 = n)) ∨
          (v.val + 3 = n ∧ (u.val + 2 = n ∨ u.val + 1 = n)) ) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      simp [hAll]
    · rw [ite_eq_right hn]
      by_cases hA : (u.val + 1 = v.val ∧ v.val + 2 < n)
      · rw [ite_eq_left hA]; simp [hA]
      · rw [ite_eq_right hA]
        by_cases hB : (v.val + 1 = u.val ∧ u.val + 2 < n)
        · rw [ite_eq_left hB]; simp [hB]
        · rw [ite_eq_right hB]
          by_cases hC : (u.val + 3 = n ∧ (v.val + 2 = n ∨ v.val + 1 = n))
          · rw [ite_eq_left hC]; simp [hC]
          · rw [ite_eq_right hC]
            by_cases hD : (v.val + 3 = n ∧ (u.val + 2 = n ∨ u.val + 1 = n))
            · rw [ite_eq_left hD]; simp [hD]
            · rw [ite_eq_right hD]; simp [hA, hB, hC, hD]
  constructor
  · intro hD; by_contra hP; exact hD (hz.mpr hP)
  · intro hP hD; exact (hz.mp hD) hP

theorem dcm_F4_mulVec_zero :
    ∀ κ : Fin 4 → ZMod 3,
      (∀ i : Fin 4, ∑ j : Fin 4, ((CartanMatrix.F₄ i j : ℤ) : ZMod 3) * κ j = 0) →
        κ = 0 := by
  decide

lemma ggBCDE_D_zero_one {n : ℕ} (hn : 4 ≤ n) {a0 b0 : Fin n}
    (ha0 : (a0 : ℕ) = 0) (hb0 : (b0 : ℕ) = 1) :
    (CartanMatrix.D n).submatrix Fin.rev Fin.rev a0 b0 ≠ 0 := by
  rw [D_apply']
  split_ifs <;> omega

lemma ggBCDE_D_zero_other {n : ℕ} (hn : 4 ≤ n) {a0 c : Fin n}
    (ha0 : (a0 : ℕ) = 0) (hc0 : (c : ℕ) ≠ 0) (hc1 : (c : ℕ) ≠ 1) :
    (CartanMatrix.D n).submatrix Fin.rev Fin.rev a0 c = 0 := by
  rw [D_apply']
  split_ifs <;> omega

lemma ggHAM_A_offdiag (n : ℕ) {i j : Fin n} (hne : i ≠ j)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) : CartanMatrix.A n i j = -1 := by
  simp only [CartanMatrix.A, Matrix.of_apply, ite_eq_right hne, ite_eq_left h]

lemma ggLK_A_right {n : ℕ} (i : Fin n) (h : (i : ℕ) + 1 < n) :
    CartanMatrix.A n i ⟨(i : ℕ) + 1, by omega⟩ = -1 := by
  simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, true_or, ↓reduceIte]
  split_ifs <;> omega

theorem ggLK_leaf_E6 (i : Fin 6) (h : ∃! c, c ≠ i ∧ CartanMatrix.E 6 i c ≠ 0) :
    i = 0 ∨ i = 1 ∨ i = 5 := by
  obtain ⟨c, -, huniq⟩ := h
  have key : ∀ c₁ c₂ : Fin 6, c₁ ≠ c₂ → c₁ ≠ i → CartanMatrix.E 6 i c₁ ≠ 0 → c₂ ≠ i →
      CartanMatrix.E 6 i c₂ ≠ 0 → False := fun c₁ c₂ h12 h1 h1' h2 h2' =>
    h12 ((huniq c₁ ⟨h1, h1'⟩).trans (huniq c₂ ⟨h2, h2'⟩).symm)
  fin_cases i
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inl (by decide))
  · exact (key 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · exact (key 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · exact (key 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · exact Or.inr (Or.inr (by decide))

lemma ggQ2NbG_D5_det :
    (((CartanMatrix.D 5).submatrix Fin.rev Fin.rev).map (Int.cast : ℤ → ZMod 3)).det ≠ 0 := by
  have hmat : ((CartanMatrix.D 5).submatrix Fin.rev Fin.rev).map (Int.cast : ℤ → ZMod 3) =
      !![2, 2, 0, 0, 0;
         2, 2, 2, 0, 0;
         0, 2, 2, 2, 2;
         0, 0, 2, 2, 0;
         0, 0, 2, 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [hmat]
  have hBA : (!![1, 1, 1, 2, 2;
                 1, 2, 2, 1, 1;
                 1, 2, 0, 0, 0;
                 2, 1, 0, 2, 0;
                 2, 1, 0, 0, 2] : Matrix (Fin 5) (Fin 5) (ZMod 3)) *
             (!![2, 2, 0, 0, 0;
                2, 2, 2, 0, 0;
                0, 2, 2, 2, 2;
                0, 0, 2, 2, 0;
                0, 0, 2, 0, 2] : Matrix (Fin 5) (Fin 5) (ZMod 3)) = 1 := by
    decide
  exact Matrix.det_ne_zero_of_left_inverse hBA

lemma ggQ2g_D_offdiag {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (CartanMatrix.D m).submatrix Fin.rev Fin.rev i j = -1 ∨
      (CartanMatrix.D m).submatrix Fin.rev Fin.rev i j = 0 := by
  rw [D_apply', ite_eq_right (fun e => hij (Fin.ext e))]
  split_ifs <;> omega

lemma ggQ2gd_nbr_iff {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    (CartanMatrix.D m).submatrix Fin.rev Fin.rev i j ≠ 0 ↔
      (i.val + 1 = j.val ∧ j.val + 2 < m) ∨
      (j.val + 1 = i.val ∧ i.val + 2 < m) ∨
      (i.val + 3 = m ∧ (j.val + 2 = m ∨ j.val + 1 = m)) ∨
      (j.val + 3 = m ∧ (i.val + 2 = m ∨ i.val + 1 = m)) := by
  rw [D_apply', ite_eq_right (fun e => hij (Fin.ext e))]
  constructor
  · intro h
    split_ifs at h with h1 h2 h3 h4 <;> omega
  · intro h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega

lemma ggQ2gs_D_self {m : ℕ} (i : Fin m) : (CartanMatrix.D m).submatrix Fin.rev Fin.rev i i = 2 := by
  simp [CartanMatrix.D]

lemma ggQ2sa_A_other (n : ℕ) {i j : Fin n} (hne : i ≠ j)
    (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val) : CartanMatrix.A n i j = 0 := by
  simp only [CartanMatrix.A, Matrix.of_apply, ite_eq_right hne,
    ite_eq_right (show ¬ (i.val + 1 = j.val ∨ j.val + 1 = i.val) from fun h => h.elim h1 h2)]

lemma ggQ2xKDa_coeff_self (n : ℕ) (i : Fin n) : CartanMatrix.A n i i = 2 := by
  simp [CartanMatrix.A]

lemma ggQ2xKDd_A_cast {m n : ℕ} (h : m = n) (i j : Fin m) :
    CartanMatrix.A n (Fin.cast h i) (Fin.cast h j) = CartanMatrix.A m i j := by
  subst h
  rfl

lemma ggQ2xKDd_A_castSucc (m : ℕ) (i j : Fin m) :
    CartanMatrix.A (m + 1) (Fin.castSucc i) (Fin.castSucc j) = CartanMatrix.A m i j := by
  rw [CartanMatrix.A, CartanMatrix.A, Matrix.of_apply, Matrix.of_apply]
  simp only [Fin.val_castSucc, Fin.castSucc_inj]

lemma ggQ2xKDd_A_next {n : ℕ} {i j : Fin n} (hij : i.val + 1 = j.val) :
    CartanMatrix.A n i j = -1 := by
  have hne : i ≠ j := by intro h'; rw [h'] at hij; omega
  rw [CartanMatrix.A, Matrix.of_apply]
  rw [ite_eq_right hne, ite_eq_left (Or.inl hij)]

lemma ggQ2xKDd_A_prev {n : ℕ} {i j : Fin n} (hij : j.val + 1 = i.val) :
    CartanMatrix.A n i j = -1 := by
  have hne : i ≠ j := by intro h'; rw [h'] at hij; omega
  rw [CartanMatrix.A, Matrix.of_apply]
  rw [ite_eq_right hne, ite_eq_left (Or.inr hij)]

lemma ggQ2xKDd_A_succ (m : ℕ) (i j : Fin m) :
    CartanMatrix.A (m + 1) (Fin.succ i) (Fin.succ j) = CartanMatrix.A m i j := by
  rw [CartanMatrix.A, CartanMatrix.A, Matrix.of_apply, Matrix.of_apply]
  simp only [Fin.val_succ, Fin.succ_inj]
  split_ifs <;> omega

lemma ggQ2xKDd_B_cast {m n : ℕ} (h : m = n) (i j : Fin m) :
    CartanMatrix.B n (Fin.cast h i) (Fin.cast h j) = CartanMatrix.B m i j := by
  subst h
  rfl

lemma ggQ2xKDd_B_castSucc (m : ℕ) (i j : Fin m) :
    CartanMatrix.B (m + 1) (Fin.castSucc i) (Fin.castSucc j) = CartanMatrix.A m i j := by
  rw [CartanMatrix.B, CartanMatrix.A, Matrix.of_apply, Matrix.of_apply]
  simp only [Fin.val_castSucc, Fin.castSucc_inj]
  split_ifs <;> omega

lemma ggQ2xKDd_B_next {n : ℕ} {i j : Fin n} (hij : i.val + 1 = j.val) :
    CartanMatrix.B n i j ≠ 0 := by
  have hne : i ≠ j := by intro h'; rw [h'] at hij; omega
  rw [CartanMatrix.B, Matrix.of_apply]
  rw [ite_eq_right hne, ite_eq_left hij]
  split_ifs <;> decide

lemma ggQ2xKDd_B_prev {n : ℕ} {i j : Fin n} (hij : j.val + 1 = i.val) :
    CartanMatrix.B n i j ≠ 0 := by
  have hne : i ≠ j := by intro h'; rw [h'] at hij; omega
  rw [CartanMatrix.B, Matrix.of_apply]
  rw [ite_eq_right hne, ite_eq_right (by omega), ite_eq_left hij]
  decide

lemma ggQ2xKDd_C_cast {m n : ℕ} (h : m = n) (i j : Fin m) :
    CartanMatrix.C n (Fin.cast h i) (Fin.cast h j) = CartanMatrix.C m i j := by
  subst h
  rfl

lemma ggQ2xKDd_C_castSucc (m : ℕ) (i j : Fin m) :
    CartanMatrix.C (m + 1) (Fin.castSucc i) (Fin.castSucc j) = CartanMatrix.A m i j := by
  rw [CartanMatrix.C, CartanMatrix.A, Matrix.of_apply, Matrix.of_apply]
  simp only [Fin.val_castSucc, Fin.castSucc_inj]
  split_ifs <;> omega

lemma ggQ2xKDd_C_next {n : ℕ} {i j : Fin n} (hij : i.val + 1 = j.val) :
    CartanMatrix.C n i j ≠ 0 := by
  have hne : i ≠ j := by intro h'; rw [h'] at hij; omega
  rw [CartanMatrix.C, Matrix.of_apply]
  rw [ite_eq_right hne, ite_eq_left hij]
  decide

lemma ggQ2xKDd_C_prev {n : ℕ} {i j : Fin n} (hij : j.val + 1 = i.val) :
    CartanMatrix.C n i j ≠ 0 := by
  have hne : i ≠ j := by intro h'; rw [h'] at hij; omega
  rw [CartanMatrix.C, Matrix.of_apply]
  rw [ite_eq_right hne, ite_eq_right (by omega), ite_eq_left hij]
  split_ifs <;> decide

lemma ggQ2xKDd_C_succ (m : ℕ) (i j : Fin m) :
    CartanMatrix.C (m + 1) (Fin.succ i) (Fin.succ j) = CartanMatrix.C m i j := by
  rw [CartanMatrix.C, CartanMatrix.C, Matrix.of_apply, Matrix.of_apply]
  simp only [Fin.val_succ, Fin.succ_inj]
  split_ifs <;> omega

lemma ggQ2xa_D_succ_succ {k : ℕ} (hk : 2 ≤ k) (i j : Fin (2 * k)) :
    (CartanMatrix.D (2 * k + 1)).submatrix Fin.rev Fin.rev i.succ j.succ =
      (CartanMatrix.D (2 * k)).submatrix Fin.rev Fin.rev i j := by
  rw [D_apply', D_apply']
  simp only [Fin.val_succ]
  split_ifs <;> omega

theorem ggResII_diag_A3 (i : Fin 3) : CartanMatrix.A 3 i i = 2 := by
  fin_cases i <;> decide

lemma ggResII_diag_A8 (i : Fin 8) : CartanMatrix.A 8 i i = 2 := by
  simp [CartanMatrix.A]

theorem ggResI_F₄_rev (i j : Fin 4) : CartanMatrix.F₄ j.rev i.rev = CartanMatrix.F₄ i j := by
  fin_cases i <;> fin_cases j <;> rfl

lemma l04fD5_swap_mul_apply {p m : ℕ} {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {h : Fin m → V} {α : Fin m → Module.Dual (ZMod p) V}
    (r : Fin m → (V ≃ₗ[ZMod p] V)) (hr : ∀ i v, r i v = v - α i v • h i)
    (hpair : ∀ i j, α i (h j) = (CartanMatrix.A m i j : ZMod p))
    {i j : Fin m} (hij : (i : ℕ) + 1 = (j : ℕ)) :
    r i (r j (h i)) = h j := by
  have hji : α j (h i) = -1 := by
    rw [hpair j i]
    have hne : ¬ (j = i) := by
      intro hh
      have hval := congrArg Fin.val hh
      omega
    have hadj : (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) := Or.inr hij
    simp only [CartanMatrix.A, Matrix.of_apply]
    rw [ite_eq_right hne, ite_eq_left hadj]
    norm_num
  have hij' : α i (h j) = -1 := by
    rw [hpair i j]
    have hne : ¬ (i = j) := by
      intro hh
      have hval := congrArg Fin.val hh
      omega
    have hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := Or.inl hij
    simp only [CartanMatrix.A, Matrix.of_apply]
    rw [ite_eq_right hne, ite_eq_left hadj]
    norm_num
  have hii : α i (h i) = 2 := by
    rw [hpair i i]
    simp [CartanMatrix.A]
  have hrj : r j (h i) = h i + h j := by
    rw [hr j (h i), hji]
    module
  have hri : r i (h i + h j) = h j := by
    rw [map_add, hr i (h i), hr i (h j), hii, hij']
    module
  rw [hrj, hri]

lemma l05nDP4_cartanA_eq_two {n : ℕ} {i j : Fin n}
    (h : CartanMatrix.A n i j = 2) : i = j := by
  by_contra hij
  simp only [CartanMatrix.A, Matrix.of_apply, hij, ite_false] at h
  split_ifs at h; omega

lemma l05nDP4_cartanA_mem (n : ℕ) (i j : Fin n) :
    CartanMatrix.A n i j = 2 ∨ CartanMatrix.A n i j = -1 ∨ CartanMatrix.A n i j = 0 := by
  by_cases hij : i = j
  · subst hij; exact Or.inl (by simp [CartanMatrix.A])
  · simp only [CartanMatrix.A, Matrix.of_apply, hij, ite_false]
    split_ifs <;> omega

lemma lr6p6_cartanE6_off (i j : Fin 6) (hij : i ≠ j) :
    CartanMatrix.E 6 i j = 0 ∨ CartanMatrix.E 6 i j = -1 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma lr6p6_coxeterE6_off (i j : Fin 6) (hij : i ≠ j) :
    CoxeterMatrix.E₆ i j = if CartanMatrix.E 6 i j = 0 then 2 else 3 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

theorem lr7dk_E6_symm : ∀ i j, (CartanMatrix.E 6) i j = (CartanMatrix.E 6) j i := fun i j =>
  Matrix.IsSymm.apply (CartanMatrix.E_isSymm 6) j i

theorem pcc_cartanB_succ (n : ℕ) (i j : Fin n) :
    CartanMatrix.B (n + 1) i.succ j.succ = CartanMatrix.B n i j := by
  simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_succ]
  split_ifs <;> omega

theorem pr_A_hsl (r : ℕ) (i j : Fin r) (hij : i ≠ j) :
    CartanMatrix.A r i j = 0 ∨ CartanMatrix.A r i j = -1 := by
  rw [CartanMatrix.A, Matrix.of_apply, ite_eq_right hij]
  by_cases h2 : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · rw [ite_eq_left h2]; exact Or.inr rfl
  · rw [ite_eq_right h2]; exact Or.inl rfl

theorem pr_A_neg_one (r : ℕ) (i j : Fin r) :
    CartanMatrix.A r i j = -1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rw [CartanMatrix.A, Matrix.of_apply]
  by_cases h : i = j
  · subst h
    simp
  · rw [ite_eq_right h]
    by_cases h2 : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · rw [ite_eq_left h2]; exact iff_of_true rfl h2
    · rw [ite_eq_right h2]; exact iff_of_false (by norm_num) h2

lemma tbnpz_cartanD3_swap (i j : Fin 3) :
    (CartanMatrix.D 3).submatrix Fin.rev Fin.rev (Equiv.swap (0 : Fin 3) 1 i)
      (Equiv.swap (0 : Fin 3) 1 j) =
      CartanMatrix.A 3 i j := by
  fin_cases i <;> fin_cases j <;> decide

end

end CFSG

end

namespace CFSG.StandardType

public lemma l04fD1_cartanA_zero_up {m : ℕ} (i j : Fin m) (hij : j.val = i.val + 2) :
    CartanMatrix.A m i j = 0 := by
  rw [pks_cartanA_entry]
  rw [ite_eq_right (by intro hh; have hv := congrArg Fin.val hh; omega),
    ite_eq_right (by intro hh; rcases hh with hh | hh <;> omega)]

end CFSG.StandardType

namespace CFSG.StandardType

public lemma l04fD1_cartanA_adj_up {m : ℕ} (i j : Fin m) (hij : j.val = i.val + 1) :
    CartanMatrix.A m j i = -1 := by
  rw [pks_cartanA_entry]
  rw [ite_eq_right (by intro hh; have hv := congrArg Fin.val hh; omega),
    ite_eq_left (Or.inr (by omega))]

end CFSG.StandardType

namespace CFSG.StandardType

public lemma l04fD1_cartanA_adj_down {m : ℕ} (i j : Fin m) (hij : j.val = i.val + 1) :
    CartanMatrix.A m i j = -1 := by
  rw [pks_cartanA_entry]
  rw [ite_eq_right (by intro hh; have hv := congrArg Fin.val hh; omega),
    ite_eq_left (Or.inl (by omega))]

end CFSG.StandardType
