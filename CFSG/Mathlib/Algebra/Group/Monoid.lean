module

public import Mathlib.GroupTheory.OrderOfElement
public import Init.Core
public import Init.Data.List.Basic
public import Init.Data.List.Lemmas
public import Init.Data.List.Pairwise
public import Init.Data.List.Range
public import Init.Data.Nat.Basic
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Monoid`

Lemmas about notions from `Mathlib.Algebra.Group.Monoid` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem b5_commute_of_conj {α : Type*} [Monoid α] {P Q Yn M : α} (hQP : Q * P = 1)
    (h : Yn * (P * M * Q) = P * M * Q * Yn) : (Q * Yn * P) * M = M * (Q * Yn * P) := by
  calc (Q * Yn * P) * M = (Q * Yn * P) * M * (Q * P) := by rw [hQP, mul_one]
    _ = Q * (Yn * (P * M * Q)) * P := by simp only [mul_assoc]
    _ = Q * (P * M * Q * Yn) * P := by rw [h]
    _ = (Q * P) * (M * (Q * Yn * P)) := by simp only [mul_assoc]
    _ = M * (Q * Yn * P) := by rw [hQP, one_mul]

theorem br_foldl {M : Type*} [Monoid M] (a : M) (l : List M) :
    l.foldl (· * ·) a = a * l.prod := by
  induction l generalizing a with
  | nil => rw [List.foldl_nil, List.prod_nil, mul_one]
  | cons x l ih => rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]

theorem classDescent_prod_map_filter {G ι : Type*} [Monoid G] (l : List ι) (p : ι → Bool)
    (g : ι → G) (h : ∀ x ∈ l, p x = false → g x = 1) :
    ((l.filter p).map g).prod = (l.map g).prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hx : p x
    · rw [List.filter_cons_of_pos hx, List.map_cons, List.prod_cons, List.map_cons,
        List.prod_cons, ih']
    · rw [List.filter_cons_of_neg hx, List.map_cons, List.prod_cons,
        h x List.mem_cons_self (by simpa using hx), one_mul, ih']

theorem eq_one_of_pow_coprime {X : Type*} [Monoid X] {x : X} {m n : ℕ} (hm : x ^ m = 1)
    (hn : x ^ n = 1) (h : Nat.Coprime m n) : x = 1 := by
  have h1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hm) (orderOf_dvd_of_pow_eq_one hn)
  rw [h.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at h1
  exact h1

theorem kl_pow_four {M : Type*} [Monoid M] (a : M) : a ^ 4 = a * a * (a * a) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]

theorem list_prod_flatMap {M α : Type*} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]

theorem list_prod_ofFn_eq_of_ne_one {G : Type*} [Monoid G] :
    ∀ {n : ℕ} (f : Fin n → G) (j : Fin n), (∀ i, i ≠ j → f i = 1) → (List.ofFn f).prod = f j
  | 0, _, j, _ => j.elim0
  | n + 1, f, j, h => by
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ (fun k hk => ?_) j h
    · intro h0
      rw [List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact h0 _ (Fin.succ_ne_zero i)
    · rw [hk 0 (Fin.succ_ne_zero k).symm, one_mul,
        list_prod_ofFn_eq_of_ne_one (fun i => f i.succ) k fun i hi =>
          hk _ fun h' => hi (Fin.succ_injective _ h')]

theorem mul_three_comm {M : Type*} [Monoid M] {x y z x' y' z' : M} (h1 : y * x' = x' * y)
    (h2 : z * x' = x' * z) (h3 : z * y' = y' * z) :
    x * y * z * (x' * y' * z') = x * x' * (y * y') * (z * z') := by
  have hz : z * (x' * y') = x' * y' * z := by
    rw [← mul_assoc, h2, mul_assoc, h3, ← mul_assoc]
  calc x * y * z * (x' * y' * z') = x * y * (z * (x' * y')) * z' := by simp only [mul_assoc]
    _ = x * y * (x' * y' * z) * z' := by rw [hz]
    _ = x * (y * x') * y' * (z * z') := by simp only [mul_assoc]
    _ = x * (x' * y) * y' * (z * z') := by rw [h1]
    _ = x * x' * (y * y') * (z * z') := by simp only [mul_assoc]

theorem pow_eq_one_of_dvd_pow_eq_one_p {M : Type*} [Monoid M] {x : M} {d n : ℕ} (hd : x ^ d = 1)
    (h : d ∣ n) : x ^ n = 1 := by
  obtain ⟨c, rfl⟩ := h
  rw [pow_mul, hd, one_pow]

theorem pow_eq_pow_mod_of_pow_eq_one {G : Type*} [Monoid G] {x : G} {n : ℕ} (h : x ^ n = 1) (m : ℕ) :
    x ^ m = x ^ (m % n) := by
  conv_lhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, h, one_pow, mul_one]

theorem pow_eq_pow_mod_three {G : Type*} [Monoid G] {x : G} (h : x ^ 3 = 1) (n : ℕ) : x ^ n = x ^ (n % 3) := by
  conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, h, one_pow, mul_one]

theorem pow_eq_self_of_pow_three {M : Type*} [Monoid M] {x : M} (hx : x ^ 3 = 1) {k : ℕ}
    (hk : k % 3 = 1) : x ^ k = x := by
  rw [← Nat.mod_add_div k 3, pow_add, pow_mul, hx, one_pow, mul_one, hk, pow_one]

theorem pow_mod_eq {G : Type*} [Monoid G] {x : G} {n : ℕ} (hx : x ^ n = 1) (m : ℕ) :
    x ^ (m % n) = x ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m n, pow_add, pow_mul, hx, one_pow, mul_one]

theorem pow_three_of_word {G : Type*} [Monoid G] {g : G} (h : g * (g * g) = 1) :
    g ^ 3 = 1 := by
  rw [← h]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem prod_map_eq_filter_mul_filter {X G : Type*} [Monoid G] (l : List X) (q : X → Bool)
    (g : X → G) (h : ∀ a ∈ l, q a = false → ∀ b ∈ l, Commute (g a) (g b)) :
    (l.map g).prod = ((l.filter q).map g).prod * ((l.filter fun a => !q a).map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ih' := ih fun c hc hqc d hd =>
      h c (List.mem_cons_of_mem a hc) hqc d (List.mem_cons_of_mem a hd)
    cases hqa : q a
    · have hc : Commute (g a) ((t.filter q).map g).prod :=
        Commute.list_prod_right _ _ fun b hb => by
          obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
          exact h a (List.mem_cons_self ..) hqa d
            (List.mem_cons_of_mem a (List.mem_filter.1 hd).1)
      rw [List.filter_cons_of_neg (by simp [hqa]), List.filter_cons_of_pos (by simp [hqa]),
        List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih', ← mul_assoc,
        hc.eq, mul_assoc]
    · rw [List.filter_cons_of_pos hqa, List.filter_cons_of_neg (by simp [hqa]), List.map_cons,
        List.map_cons, List.prod_cons, List.prod_cons, ih', mul_assoc]

theorem prod_map_filter_of_eq_one {X G : Type*} [Monoid G] (L : List X) (q : X → Bool)
    (f : X → G) (h : ∀ x ∈ L, q x = false → f x = 1) :
    ((L.filter q).map f).prod = (L.map f).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have ih' := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    by_cases ha : q a = true
    · rw [List.filter_cons_of_pos ha, List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons, ih']
    · rw [List.filter_cons_of_neg ha, List.map_cons, List.prod_cons,
        h a (by simp) (by simpa using ha), one_mul, ih']

section

theorem kgLangExcTorusAux_prod_range_mul_succ {M : Type*} [Monoid M] (k : ℕ)
    (f : ℕ → M) :
    ((List.range k).map f).prod * f k = f 0 * ((List.range k).map (fun i => f (i + 1))).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
    rw [ih, mul_assoc]

theorem pow_mul_pow_mul_pow {M : Type*} [Monoid M] {A B C : M} (hAB : Commute A B)
    (hAC : Commute A C) (hBC : Commute B C) (i j k i' j' k' : ℕ) :
    A ^ i * B ^ j * C ^ k * (A ^ i' * B ^ j' * C ^ k') =
      A ^ (i + i') * B ^ (j + j') * C ^ (k + k') := by
  have h1 : B ^ j * C ^ k * A ^ i' = A ^ i' * (B ^ j * C ^ k) :=
    ((hAB.pow_pow i' j).symm.mul_left (hAC.pow_pow i' k).symm).eq
  have h2 : C ^ k * B ^ j' = B ^ j' * C ^ k := (hBC.pow_pow j' k).symm.eq
  calc A ^ i * B ^ j * C ^ k * (A ^ i' * B ^ j' * C ^ k')
      = A ^ i * (B ^ j * C ^ k * A ^ i') * B ^ j' * C ^ k' := by simp only [mul_assoc]
    _ = A ^ i * (A ^ i' * (B ^ j * C ^ k)) * B ^ j' * C ^ k' := by rw [h1]
    _ = A ^ i * A ^ i' * B ^ j * (C ^ k * B ^ j') * C ^ k' := by simp only [mul_assoc]
    _ = A ^ i * A ^ i' * B ^ j * (B ^ j' * C ^ k) * C ^ k' := by rw [h2]
    _ = A ^ (i + i') * B ^ (j + j') * C ^ (k + k') := by simp only [pow_add, mul_assoc]

theorem pow_three_eq_one_of_braid {M : Type*} [Monoid M] {a b : M} (ha : a * a = 1)
    (hb : b * b = 1) (h : a * b * a = b * a * b) : (a * b) ^ 3 = 1 := by
  calc (a * b) ^ 3 = (a * b * a) * (b * a * b) := by simp only [pow_succ, pow_zero, one_mul,
        mul_assoc]
    _ = b * a * (b * b) * a * b := by rw [h]; simp only [mul_assoc]
    _ = 1 := by rw [hb, mul_one, mul_assoc b a a, ha, mul_one, hb]

theorem sum_ite_eq_of_nodup' {α M : Type*} [DecidableEq α] [AddCommMonoid M] (L : List α)
    (hnd : L.Nodup) (δ : α) (f : α → M) :
    (L.map fun γ => if γ = δ then f γ else 0).sum = if δ ∈ L then f δ else 0 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, ih hnd.2]
    by_cases hx : x = δ
    · subst hx
      simp [hnd.1]
    · simp [hx, Ne.symm hx]

end

end CFSG
