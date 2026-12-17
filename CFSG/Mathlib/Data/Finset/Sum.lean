module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Ring.RingNF

/-!
# Supplementary lemmas for `Mathlib.Data.Finset.Sum`

Lemmas about notions from `Mathlib.Data.Finset.Sum` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem card_filter_pow_two_pow_le {B : Type*} [Group B] [Fintype B] [DecidableEq B]
    (hcomm : ∀ a b : B, a * b = b * a)
    (h1 : (Finset.univ.filter fun x : B => x ^ 2 = 1).card ≤ 2) (j : ℕ) :
    (Finset.univ.filter fun x : B => x ^ 2 ^ j = 1).card ≤ 2 ^ j := by
  induction j with
  | zero =>
    rw [pow_zero]
    refine le_of_eq ?_
    rw [Finset.card_eq_one]
    exact ⟨1, by ext x; simp⟩
  | succ j ih =>
    set T := Finset.univ.filter fun x : B => x ^ 2 ^ (j + 1) = 1
    have himg : T.image (fun x => x ^ 2) ⊆ Finset.univ.filter fun x : B => x ^ 2 ^ j = 1 := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← pow_mul, ← pow_succ']
      exact hx
    have hfib : ∀ y ∈ T.image (fun x => x ^ 2), (T.filter fun x => x ^ 2 = y).card ≤ 2 := by
      intro y hy
      obtain ⟨x₀, -, rfl⟩ := Finset.mem_image.mp hy
      refine le_trans ?_ h1
      refine Finset.card_le_card_of_injOn (fun x => x * x₀⁻¹) ?_ ?_
      · intro x hx
        simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx ⊢
        rw [Commute.mul_pow (hcomm x x₀⁻¹), hx.2, inv_pow, mul_inv_cancel]
      · intro x _ y _ hxy
        simpa using hxy
    calc T.card ≤ 2 * (T.image fun x => x ^ 2).card := Finset.card_le_mul_card_image T 2 hfib
      _ ≤ 2 * 2 ^ j := Nat.mul_le_mul_left 2 ((Finset.card_le_card himg).trans ih)
      _ = 2 ^ (j + 1) := by rw [pow_succ, mul_comm]

theorem exists_two_elem_lift {X Y : Type*} [Group X] [Finite X] [Group Y] (f : X →* Y) (x : X)
    {m : ℕ} (hm : f x ^ (2 ^ m) = 1) : ∃ y : X, (∃ j : ℕ, y ^ (2 ^ j) = 1) ∧ f y = f x := by
  obtain ⟨a, u, hu, hau⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos x).ne'
  have hcop : u.Coprime (orderOf (f x)) :=
    Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hm)
      (Nat.Coprime.pow_right m (Odd.coprime_two_right hu))
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨x ^ (u * k), ⟨a, ?_⟩, ?_⟩
  · rw [← pow_mul, show u * k * 2 ^ a = orderOf x * k by rw [hau]; ring, pow_mul,
      pow_orderOf_eq_one, one_pow]
  · rw [map_pow, pow_mul, hk]

end CFSG
