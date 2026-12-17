module

public import Mathlib.Algebra.Field.ZMod
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.List.Basic
public import Init.Data.List.BasicAux
public import Init.Data.List.Lemmas
public import Init.Data.List.Range
public import Init.Data.List.Zip
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.NeZero
public import Init.Data.Zero
public import Init.GetElem
public import Init.SimpLemmas
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Supplementary lemmas for `Mathlib.Combinatorics.Additive.FreimanHom`

Lemmas about notions from `Mathlib.Combinatorics.Additive.FreimanHom` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_finset_card_four {r : ℕ} [Fact r.Prime] (h5 : 5 ≤ r) :
    ∃ s : Finset (ZMod r), s.card = 4 := by
  obtain ⟨t, -, ht⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (ZMod r)))
    (n := 4) (by rw [Finset.card_univ, ZMod.card]; omega)
  exact ⟨t, ht⟩

theorem two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')

section

variable {p : ℕ}

theorem gen_of_ne_one (hp : p.Prime) {a : Multiplicative (ZMod p)} (ha : a ≠ 1)
    (b : Multiplicative (ZMod p)) : ∃ n : ℕ, a ^ n = b := by
  have := Fact.mk hp
  have ha' : Multiplicative.toAdd a ≠ 0 := by
    intro h
    apply ha
    rw [← ofAdd_toAdd a, h, ofAdd_zero]
  refine ⟨(Multiplicative.toAdd b / Multiplicative.toAdd a).val, ?_⟩
  rw [← ofAdd_toAdd a, ← ofAdd_nsmul, ← ofAdd_toAdd b]
  congr 1
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
  exact div_mul_cancel₀ _ ha'

end

section

lemma exists_pow_eq_of_ne_one {p : ℕ} (hp : p.Prime)
    {a b : Multiplicative (ZMod p)} (ha : a ≠ 1) : ∃ c : ℕ, a ^ c = b := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hA : a.toAdd ≠ 0 := fun h => ha (toAdd_eq_zero.mp h)
  refine ⟨(b.toAdd / a.toAdd).val, ?_⟩
  apply (Multiplicative.toAdd).injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  exact div_mul_cancel₀ b.toAdd hA

lemma fr_inv_ne_self {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a : Multiplicative (ZMod p)} (ha : a ≠ 1) : a⁻¹ ≠ a := by
  intro h
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hsq : a * a = 1 := by
    nth_rewrite 2 [h.symm]
    exact mul_inv_cancel a
  have h2 : Multiplicative.toAdd (a ^ 2) = 0 := by
    rw [show a ^ 2 = 1 by rw [sq]; exact hsq, toAdd_one]
  rw [toAdd_pow, nsmul_eq_mul] at h2
  have hsum : Multiplicative.toAdd a + Multiplicative.toAdd a = 0 := by
    simpa [two_mul] using h2
  exact ha (by rw [← toAdd_eq_zero]; exact (ZMod.add_self_eq_zero_iff_eq_zero hpodd).mp hsum)

lemma ggBCDE_sum_nat_indicator (p m : ℕ) (k : ℕ) (hk : k < m)
    (c : ZMod p) (g : Fin m → ZMod p) :
    ∑ l : Fin m, (if (l:ℕ) = k then c else 0) * g l = c * g ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro b _ hb
    have hb' : (b:ℕ) ≠ k := fun h => hb (Fin.ext h)
    simp [hb']
  · intro h; exact absurd (Finset.mem_univ _) h

theorem linAlg_neg_one_ne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (-1 : ZMod p) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm hp2)⟩
  exact ZMod.neg_one_ne_one

theorem list_range_sum (f : ℕ → ZMod 2) (m : ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

lemma pff_foldl_range_map (p D : ℕ) (F : ℕ → ℕ) :
    ((((List.range D).map F).foldl (· + ·) 0 : ℕ) : ZMod p) = ∑ i : Fin D, (F i.val : ZMod p) := by
  induction D with
  | zero => simp
  | succ D ih =>
      rw [List.range_succ, List.map_append, List.foldl_append]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      rw [Nat.cast_add, ih, Fin.sum_univ_castSucc]
      simp

lemma pk3_sum_zipWith_fin {p : ℕ} :
    ∀ (a b : List ℕ), a.length = b.length →
      ((List.zipWith (fun x y => ((x * y : ℕ) : ZMod p)) a b).sum) =
        ∑ j : Fin a.length,
          (((a.getD j.val 0 : ℕ) : ZMod p) * ((b.getD j.val 0 : ℕ) : ZMod p)) := by
  intro a
  induction a with
  | nil =>
      intro b h
      have hb : b = [] := List.length_eq_zero_iff.mp h.symm
      subst hb
      simp
  | cons x as ih =>
      intro b h
      cases b with
      | nil => simp at h
      | cons y bs =>
          have h' : as.length = bs.length := Nat.succ.inj h
          rw [List.zipWith, List.sum_cons, ih bs h', List.length_cons,
            Fin.sum_univ_succ (n := as.length)]
          simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
          rw [Nat.cast_mul]

theorem sum_univ_zmod_three (g : ZMod 3 → ℕ) : ∑ a, g a = g 0 + g 1 + g 2 :=
  Fin.sum_univ_three g

section

open Matrix Module Multiplicative
variable {p : ℕ}

theorem zmod_mul_right_cancel (hp : p.Prime) {a b k : ZMod p} (hk : k ≠ 0)
    (hab : a * k = b * k) : a = b := by
  have : Fact p.Prime := ⟨hp⟩
  exact mul_right_cancel₀ hk hab

end

section

open scoped commutatorElement
variable {p : ℕ}

set_option linter.unusedSectionVars false in
theorem zmod_mul_eq_zero (hp : p.Prime) {a b : ZMod p} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have := Fact.mk hp
  exact mul_eq_zero.1 h

end

section

variable {p : ℕ}

theorem ggTBJSpC_ofAdd_one_ne_one (hp : p.Prime) : Multiplicative.ofAdd (1 : ZMod p) ≠ 1 := by
  have := Fact.mk hp
  intro h
  have h1 := congrArg Multiplicative.toAdd h
  rw [toAdd_ofAdd, toAdd_one] at h1
  exact one_ne_zero h1

end

end

end CFSG

end

namespace CFSG.StandardType

public lemma coord_one_ne_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (1 : ZMod p) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod p) = 0 := by
    have h' := congrArg (fun x : ZMod p => x + 1) h
    simpa [one_add_one_eq_two] using h'
  exact two_ne_zero_zmod hp hp2 h2

end CFSG.StandardType
