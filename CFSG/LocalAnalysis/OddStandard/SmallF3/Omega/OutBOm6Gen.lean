module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup
open CFSG.ComponentClassification.PerfectAutomorphisms

theorem aor_conj_range_of_card_outer_dvd {X : Type} [Group X] (hX : Group.IsPerfect X) {m : ℕ}
    (h : Nat.card (CFSG.ComponentClassification.OuterAutomorphisms.Outer (X ⧸ center X)) ∣ 2 ^ m) :
    ∀ (α : MulAut X) (k : ℕ), Odd k → α ^ k ∈ (MulAut.conj : X →* MulAut X).range →
      α ∈ (MulAut.conj : X →* MulAut X).range := by
  intro α k hk hα
  have := hX
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h
  have hidx :
      (CFSG.ComponentClassification.OuterAutomorphisms.inner (X ⧸ center X)).index = 2 ^ j := hj
  set Φ := centerQuotientHom X with hΦdef
  have hΦconj : ∀ x : X, Φ (MulAut.conj x) = MulAut.conj (QuotientGroup.mk' (center X) x) :=
    fun x => ComponentClassification.PerfectAutomorphisms.centerQuotientHom_conj x
  have hΦ : Function.Injective Φ := centerQuotientHom_injective X
  have hI : (CFSG.ComponentClassification.OuterAutomorphisms.inner (X ⧸ center X)).comap Φ =
      (MulAut.conj : X →* MulAut X).range := by
    ext β
    rw [mem_comap]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center X) y
      exact ⟨x, hΦ ((hΦconj x).trans hy)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, (hΦconj x).symm⟩
  rw [← hI] at hα ⊢
  rw [mem_comap, map_pow] at hα
  exact mem_of_pow_mem_of_index_eq_two_pow hidx hk hα

end CFSG.OddStandard.SmallF3.Omega
