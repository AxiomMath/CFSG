module

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.FieldTheory.Finite.Basic
import CFSG.Mathlib.Algebra.Order.Star.Basic
import CFSG.Shared.Mathlib.RingTheory.RegularLocalRing.Defs_11

public section

namespace CFSG.RankThree.GF2n.Stroth80

theorem ringEquiv_eq_of_sq_eq_one {K : Type} [Field K] [Finite K] (σ τ : K ≃+* K)
    (hσ : σ * σ = 1) (hτ : τ * τ = 1) (hσ1 : σ ≠ 1) (hτ1 : τ ≠ 1) : σ = τ := by
  classical
  have := isCyclic_ringEquiv K
  have : Finite (K ≃+* K) := by
    have : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
    exact Finite.of_injective (fun σ : K ≃+* K => (σ : K → K))
      (fun a b h => RingEquiv.ext (congrFun h))
  have := Fintype.ofFinite (K ≃+* K)
  by_contra hne
  have hcard := IsCyclic.card_pow_eq_one_le (α := K ≃+* K) (n := 2) (by norm_num)
  have hsub : ({1, σ, τ} : Finset (K ≃+* K)) ⊆ Finset.univ.filter (fun a => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases ha with rfl | rfl | rfl
    · simp
    · rw [pow_two]; exact hσ
    · rw [pow_two]; exact hτ
  have h3 : ({1, σ, τ} : Finset (K ≃+* K)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hne
    · simp [Ne.symm hσ1, Ne.symm hτ1]
  have := Finset.card_le_card hsub
  omega

end CFSG.RankThree.GF2n.Stroth80
