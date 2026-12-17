module

public import Init.Core
public import Init.Data.Cast
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Lean.Elab.Tactic.Omega.MinNatAbs
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure`

Lemmas about notions from `Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem charP_algebraicClosure_two {K : Type} [Field K] [CharP K 2] :
    CharP (AlgebraicClosure K) 2 :=
  (Algebra.charP_iff (K := K) (L := AlgebraicClosure K) 2).symm.mpr inferInstance

lemma ggJSt1_cast_orderOf_ne_zero {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    [CharP K 2] {b : GL ι K} (hodd : Odd (orderOf b)) :
    (orderOf b : AlgebraicClosure K) ≠ 0 := by
  have : CharP (AlgebraicClosure K) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective 2
  intro h0
  have h2 : (2 : ℕ) ∣ orderOf b :=
    (CharP.cast_eq_zero_iff (AlgebraicClosure K) 2 (orderOf b)).mp h0
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)

lemma ggJSt3_cast_orderOf_ne_zero {K : Type} [Field K] [CharP K 2] {n : ℕ}
    (h : Odd n) : (n : AlgebraicClosure K) ≠ 0 := by
  have : CharP (AlgebraicClosure K) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective 2
  intro h0
  have h2 : (2 : ℕ) ∣ n := (CharP.cast_eq_zero_iff (AlgebraicClosure K) 2 n).mp h0
  exact (Nat.not_even_iff_odd.mpr h) (even_iff_two_dvd.mpr h2)

theorem ggKGEp_units_map_fr_eq_pow
    {K : Type} [Field K] (Fr : AlgebraicClosure K →+* AlgebraicClosure K)
    (hFr : ∀ c, Fr c = c ^ Nat.card K) (u : (AlgebraicClosure K)ˣ) :
    Units.map Fr.toMonoidHom u = u ^ Nat.card K := by
  apply Units.ext
  rw [Units.coe_map]
  change Fr ↑u = ↑u ^ Nat.card K
  rw [hFr]

theorem natCast_ne_zero_algebraicClosure {K : Type} [Field K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hpK : ¬ p ∣ Nat.card K) : ((p : ℕ) : AlgebraicClosure K) ≠ 0 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hℓ, hn⟩ := FiniteField.card K (ringChar K)
  have : CharP K (ringChar K) := ringChar.charP K
  have : CharP (AlgebraicClosure K) (ringChar K) :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective _
  rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure K) (ringChar K)]
  intro h
  have hpe : ringChar K = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).1 h
  apply hpK
  rw [Nat.card_eq_fintype_card, hn, hpe]
  exact dvd_pow_self p n.pos.ne'

theorem ringChar_algebraicClosure (K : Type) [Field K] : ringChar (AlgebraicClosure K) = ringChar K := by
  have : CharP (AlgebraicClosure K) (ringChar K) :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective _
  exact ringChar.eq (AlgebraicClosure K) (ringChar K)

lemma tcPSL_natCast_ne_zero {K : Type} [Field K] {p : ℕ} (hp : (p : K) ≠ 0) :
    (p : AlgebraicClosure K) ≠ 0 := by
  intro h
  apply hp
  apply (algebraMap K (AlgebraicClosure K)).injective
  rw [← map_natCast (algebraMap K (AlgebraicClosure K)) p] at h
  simpa using h

end CFSG
