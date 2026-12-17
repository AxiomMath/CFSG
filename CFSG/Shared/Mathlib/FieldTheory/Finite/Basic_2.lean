module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.FieldTheory.Finite.Basic

namespace CFSG.RankThree.PartTwo.Sec11.Item1118Res3Proof
open Polynomial
variable {F : Type*} [Field F]

public theorem exists_normForm_eq [Finite F] (h3 : (3 : F) ≠ 0) (u : F) :
    ∃ x y : F, x ^ 2 - x * y + y ^ 2 = u := by
  classical
  have : Fintype F := Fintype.ofFinite F
  by_cases h2 : ringChar F = 2
  · obtain ⟨x, hx⟩ := FiniteField.isSquare_of_char_two h2 u
    exact ⟨x, 0, by rw [hx]; ring⟩
  · have h2' : (2 : F) ≠ 0 := Ring.two_ne_zero h2
    have hf : degree (X ^ 2 : F[X]) = 2 := by rw [degree_X_pow]; norm_num
    have hg : degree (C 3 * X ^ 2 - C (4 * u) : F[X]) = 2 := by
      rw [degree_sub_C (by rw [degree_C_mul_X_pow 2 h3]; norm_num), degree_C_mul_X_pow 2 h3]
      norm_num
    obtain ⟨a, b, hab⟩ :=
      FiniteField.exists_root_sum_quadratic hf hg (FiniteField.odd_card_of_char_ne_two h2)
    simp only [eval_pow, eval_X, eval_sub, eval_mul, eval_C] at hab
    obtain ⟨h, hh⟩ : ∃ h : F, 2 * h = 1 := ⟨2⁻¹, mul_inv_cancel₀ h2'⟩
    refine ⟨(a + b) * h, b, ?_⟩
    linear_combination h ^ 2 * hab + (h * a * b - b ^ 2 * (h + 1) + u * (2 * h + 1)) * hh

end CFSG.RankThree.PartTwo.Sec11.Item1118Res3Proof

namespace CFSG.RankThree.PartTwo.Sec11.Item1118Res3Proof

public theorem fin_two_eq_of {α : Type*} {a b c d a' b' c' d' : α} (h₁ : a = a') (h₂ : b = b')
    (h₃ : c = c') (h₄ : d = d') : !![a, b; c, d] = !![a', b'; c', d'] := by
  rw [h₁, h₂, h₃, h₄]

end CFSG.RankThree.PartTwo.Sec11.Item1118Res3Proof

namespace CFSG

public theorem odd_card_sub_one_of_charTwo {F : Type*} [Field F] [Finite F] [CharP F 2] :
    Odd (Nat.card F - 1) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  rw [Nat.card_eq_fintype_card, hn]
  exact Nat.Even.sub_odd Nat.one_le_two_pow (Nat.even_pow.2 ⟨even_two, n.pos.ne'⟩) odd_one

end CFSG

namespace CFSG
open scoped commutatorElement
variable {K : Type*} [Field K]

public theorem _root_.CFSG.LocalAnalysis.ComponentInitial.LinearFieldFour.pow_three_eq_one (hK : Nat.card K = 4) {a : K} (ha : a ≠ 0) : a ^ 3 = 1 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
  have : Fintype K := Fintype.ofFinite K
  have h := FiniteField.pow_card_sub_one_eq_one a ha
  rwa [← Nat.card_eq_fintype_card, hK] at h

end CFSG

namespace CFSG
open scoped commutatorElement
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem involCard_even : Even (Nat.card K) := by
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact Nat.even_iff.2 ((FiniteField.even_card_iff_char_two (F := K)).1 (ringChar.eq K 2))

end CFSG

namespace CFSG.CGT.PushingUpLit.A78Sp4
variable {K : Type*} [Field K] [Finite K] [CharP K 2]

public theorem odd_card_units : Odd (Nat.card Kˣ) := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K 2
  rw [Nat.card_eq_fintype_card, Fintype.card_units, hn]
  exact Nat.Even.sub_odd Nat.one_le_two_pow ((Nat.even_pow).2 ⟨even_two, n.ne_zero⟩) odd_one

end CFSG.CGT.PushingUpLit.A78Sp4

namespace CFSG.GH74.KGroups.L3Eps
open scoped MatrixGroups
variable {K : Type*} [Field K]

public theorem odd_card_of_ringChar_ne_two [Finite K] (hK2 : ringChar K ≠ 2) : Odd (Nat.card K) := by
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact Nat.odd_iff.2 (FiniteField.odd_card_of_char_ne_two hK2)

end CFSG.GH74.KGroups.L3Eps

namespace CFSG.BenderSuzuki.Converse
open CFSG
open Matrix
universe u
variable {K : Type u} [Field K] [Finite K]

/-- A finite field of order a power of two has characteristic two. -/
public theorem charP_two_of_card {n : ℕ} (_hn : n ≠ 0) (hcard : Nat.card K = 2 ^ n) :
    CharP K 2 := by
  have : Fintype K := Fintype.ofFinite _
  obtain ⟨p, hp⟩ := CharP.exists K
  have := hp
  have hprime : Nat.Prime p := CharP.char_is_prime K p
  have : Fact (Nat.Prime p) := ⟨hprime⟩
  obtain ⟨m, -, hcardp⟩ := FiniteField.card K p
  have hcard' : Fintype.card K = 2 ^ n := by rw [← Nat.card_eq_fintype_card]; exact hcard
  have hpd : p ∣ 2 ^ n := by
    rw [← hcard', hcardp]
    exact dvd_pow_self p m.2.ne'
  have hp2 : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).1 (hprime.dvd_of_dvd_pow hpd)
  subst hp2
  exact hp

end CFSG.BenderSuzuki.Converse

namespace CFSG
open scoped commutatorElement
variable {K : Type} [Field K] [CharP K 2]

public theorem exists_sq_K [Finite K] (x : K) : ∃ y : K, y ^ 2 = x := by
  obtain ⟨y, hy⟩ := FiniteField.isSquare_of_char_two (ringChar.eq K 2) x
  exact ⟨y, by rw [hy, sq]⟩

end CFSG

namespace CFSG
open scoped Pointwise
variable {k : Type} [Field k] [Finite k] [CharP k 2]

omit [CharP k 2] in
public theorem pow_four_eq_self (hk : Nat.card k = 4) (x : k) : x ^ 4 = x := by
  have := Fintype.ofFinite k
  have h := FiniteField.pow_card x
  rwa [Fintype.card_eq_nat_card, hk] at h

end CFSG

namespace CFSG.StandardType.QTwoFrameTorus

public lemma frame_pow_three_eq_one {M : Type} [Field M] [Finite M] (hM : Nat.card M = 4)
    {a : M} (ha : a ≠ 0) : a ^ 3 = 1 := by
  let _ : Fintype M := Fintype.ofFinite M
  have h := FiniteField.pow_card_sub_one_eq_one a ha
  have hcard : Fintype.card M = 4 := by rw [← Nat.card_eq_fintype_card, hM]
  rw [hcard] at h
  exact h

end CFSG.StandardType.QTwoFrameTorus

namespace CFSG

public theorem eq_zero_or_eq_one_of_natCard_two {F : Type*} [Field F] [Finite F] (hF : Nat.card F = 2)
    (a : F) : a = 0 ∨ a = 1 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  rcases eq_or_ne a 0 with h0 | h0
  · exact Or.inl h0
  · right
    have h := FiniteField.pow_card_sub_one_eq_one a h0
    rwa [← Nat.card_eq_fintype_card, hF, show 2 - 1 = 1 from rfl, pow_one] at h

end CFSG

namespace CFSG.Quasithin.He11
variable {F : Type*} [Field F] [Finite F] [CharP F 2]

public theorem exists_card_eq_two_pow : ∃ n : ℕ, 0 < n ∧ Nat.card F = 2 ^ n := by
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card]; exact hn⟩

end CFSG.Quasithin.He11

namespace CFSG.Quasithin.Vol2.Ch10.C3.Om
open scoped Matrix
variable {K : Type} [Field K] [CharP K 2] [Finite K]

public theorem two_dvd_card : 2 ∣ Nat.card K := by
  have : Fintype K := Fintype.ofFinite K
  have h := Nat.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card] at h
  exact (CharP.cast_eq_zero_iff K 2 _).mp h

end CFSG.Quasithin.Vol2.Ch10.C3.Om

namespace CFSG
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem spFlag_card_eq_two_pow : ∃ f : ℕ, 1 ≤ f ∧ Nat.card K = 2 ^ f := by
  have := Fintype.ofFinite K
  obtain ⟨n, -, hn⟩ := FiniteField.card K 2
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

end CFSG
