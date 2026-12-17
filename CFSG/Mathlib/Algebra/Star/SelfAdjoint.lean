module

public import Mathlib.Data.Nat.Prime.Basic
public import TauCeti.Algebra.Group.Coprime
public import Init.Core
public import Init.Data.Cast
public import Init.Data.Int.Basic
public import Init.Data.Int.Lemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Lemmas
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Tactic.Group

/-!
# Supplementary lemmas for `Mathlib.Algebra.Star.SelfAdjoint`

Lemmas about notions from `Mathlib.Algebra.Star.SelfAdjoint` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem mem_of_sq_mem {X : Type} [Group X] {N : Subgroup X} {x : X} {m : ℕ}
    (hm : Odd m) (hx : x ^ m = 1) (h2 : x ^ 2 ∈ N) : x ∈ N := by
  obtain ⟨j, rfl⟩ := hm
  have h3 : x = (x ^ 2) ^ (j + 1) := by
    rw [← pow_mul, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, pow_succ, hx, one_mul]
  rw [h3]
  exact N.pow_mem h2 _

section

open Subgroup
variable {G : Type*} [Group G]

theorem mem_of_odd_pow_mem {K : Subgroup G} {g : G} {k m : ℕ} (hk : g ^ 2 ^ k = 1) (hm : Odd m)
    (hgm : g ^ m ∈ K) : g ∈ K := by
  obtain ⟨i, j, hij⟩ := TauCeti.exists_zpow_mul_zpow_eq_of_coprime (G := G)
    (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hm))
  rw [← hij g, hk, one_zpow, one_mul]
  exact zpow_mem hgm j

end

section

open Subgroup
variable {G : Type} [Group G]

theorem mem_of_pow_odd {H : Subgroup G} {g : G} {m e : ℕ} (hm : Odd m) (h1 : g ^ m ∈ H)
    (h2 : g ^ 2 ^ e ∈ H) : g ∈ H := by
  have hc : Nat.Coprime m (2 ^ e) := Nat.Coprime.pow_right e (Nat.coprime_two_right.mpr hm)
  have hg := Nat.gcd_eq_gcd_ab m (2 ^ e)
  rw [hc.gcd_eq_one, Nat.cast_one] at hg
  have h3 : g = (g ^ m) ^ (Nat.gcdA m (2 ^ e)) * (g ^ 2 ^ e) ^ (Nat.gcdB m (2 ^ e)) := by
    rw [← zpow_natCast g m, ← zpow_natCast g (2 ^ e), ← zpow_mul, ← zpow_mul, ← zpow_add, ← hg,
      zpow_one]
  rw [h3]
  exact mul_mem (zpow_mem h1 _) (zpow_mem h2 _)

end

section

theorem claim3_appendixI_semilinear_unique
    {G F U : Type*} [Group G] [Field F] [Group U]
    (Q0 : Subgroup G) (q0_add : Q0 ≃* Multiplicative F)
    (u_add : U →* (Q0 ≃* Q0)) (s : Q0) (hs : (s : G) ≠ 1)
    (u : U) (σ τ : F ≃+* F)
    (hσ : ∀ lambda : F, ∀ x : Q0,
      u_add u (q0_add.symm
        (Multiplicative.ofAdd (lambda * Multiplicative.toAdd (q0_add x)))) =
      q0_add.symm
        (Multiplicative.ofAdd
          (σ lambda * Multiplicative.toAdd (q0_add (u_add u x)))))
    (hτ : ∀ lambda : F, ∀ x : Q0,
      u_add u (q0_add.symm
        (Multiplicative.ofAdd (lambda * Multiplicative.toAdd (q0_add x)))) =
      q0_add.symm
        (Multiplicative.ofAdd
          (τ lambda * Multiplicative.toAdd (q0_add (u_add u x))))) :
    σ = τ := by
  ext lambda
  have hs_ne : s ≠ 1 := by
    intro hsone
    exact hs (congrArg Subtype.val hsone)
  have hus_ne : u_add u s ≠ 1 := by
    intro husone
    apply hs_ne
    apply (u_add u).injective
    simpa using husone
  have hus_coord_ne : Multiplicative.toAdd (q0_add (u_add u s)) ≠ 0 := by
    intro huszero
    apply hus_ne
    apply q0_add.injective
    simpa using (toAdd_eq_zero.mp huszero)
  have hcoord := congrArg Multiplicative.toAdd
    (congrArg q0_add ((hσ lambda s).symm.trans (hτ lambda s)))
  have hprod :
      σ lambda * Multiplicative.toAdd (q0_add (u_add u s)) =
        τ lambda * Multiplicative.toAdd (q0_add (u_add u s)) := by
    simpa using hcoord
  exact mul_right_cancel₀ hus_coord_ne hprod

theorem ksm_pow_odd_inverts {S : Type} [Group S] {s : S} {D : Subgroup S}
    (hs : ∀ d ∈ D, s * d * s⁻¹ = d⁻¹) {m : ℕ} (hm : Odd m) :
    ∀ d ∈ D, s ^ m * d * (s ^ m)⁻¹ = d⁻¹ := by
  have h2 : ∀ d ∈ D, s ^ 2 * d * (s ^ 2)⁻¹ = d := by
    intro d hd
    have h1 := hs d hd
    have h1' := hs d⁻¹ (D.inv_mem hd)
    rw [inv_inv] at h1'
    calc s ^ 2 * d * (s ^ 2)⁻¹ = s * (s * d * s⁻¹) * s⁻¹ := by rw [pow_two]; group
      _ = s * d⁻¹ * s⁻¹ := by rw [h1]
      _ = d := h1'
  have key : ∀ j : ℕ, ∀ d ∈ D, s ^ (2 * j + 1) * d * (s ^ (2 * j + 1))⁻¹ = d⁻¹ := by
    intro j
    induction j with
    | zero => intro d hd; simpa using hs d hd
    | succ j ih =>
      intro d hd
      have e1 : s ^ (2 * (j + 1) + 1) = s ^ 2 * s ^ (2 * j + 1) := by
        rw [← pow_add]; congr 1; ring
      rw [e1]
      generalize s ^ (2 * j + 1) = u at ih ⊢
      calc s ^ 2 * u * d * (s ^ 2 * u)⁻¹ = s ^ 2 * (u * d * u⁻¹) * (s ^ 2)⁻¹ := by group
        _ = s ^ 2 * d⁻¹ * (s ^ 2)⁻¹ := by rw [ih d hd]
        _ = (s ^ 2 * d * (s ^ 2)⁻¹)⁻¹ := by group
        _ = d⁻¹ := by rw [h2 d hd]
  obtain ⟨j, rfl⟩ := hm
  exact key j

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

end

section

open scoped Pointwise
variable {G : Type} [Group G]

lemma z_mem_of_two_pow_mem {J' : Subgroup G} :
    ∀ (n : ℕ) (a : G) (m : ℕ), Odd m → a ^ m = 1 → a ^ (2 ^ n) ∈ J' → a ∈ J' := by
  intro n
  induction n with
  | zero => intro a m _ _ h; simpa using h
  | succ n ih =>
    intro a m hm ha h
    have h2 : a ^ 2 ∈ J' := by
      refine ih (a ^ 2) m hm ?_ ?_
      · rw [← pow_mul, mul_comm, pow_mul, ha, one_pow]
      · rwa [← pow_mul, ← pow_succ']
    obtain ⟨k, hk⟩ := exists_pow_eq_pow_two_mul ha hm 1
    rw [pow_one, pow_mul] at hk
    rw [hk]
    exact J'.pow_mem h2 k

end

section

open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

theorem pow_not_mem_of_sq_mem {H : Subgroup G} {y : G} (hy : y ∉ H)
    (hy2 : y ^ 2 ∈ H) : ∀ m : ℕ, Odd m → y ^ m ∉ H := by
  intro m hm
  obtain ⟨k, rfl⟩ := hm
  have hpow : y ^ (2 * k + 1) = (y ^ 2) ^ k * y := by
    rw [pow_succ, pow_mul]
  rw [hpow]
  intro hmem
  apply hy
  have hk : (y ^ 2) ^ k ∈ H := H.pow_mem hy2 k
  convert H.mul_mem (H.inv_mem hk) hmem using 1
  group

end

end

end CFSG
