module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Supplementary lemmas for `Mathlib.Algebra.Polynomial.UnitTrinomial`

Lemmas about notions from `Mathlib.Algebra.Polynomial.UnitTrinomial` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

open Polynomial in
lemma coprime_sub_C {K : Type} [Field K] {a b : K} (h : a ≠ b) :
    IsCoprime (Polynomial.X - Polynomial.C a : K[X]) (Polynomial.X - Polynomial.C b) :=
  Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr h))

open Polynomial in
theorem ggK1Dm_sum_natDegree_le {K : Type} [Field K] {S : Finset K[X]} {Q : K[X]}
    (hpair : (↑S : Set K[X]).Pairwise IsCoprime) (hmon : ∀ h ∈ S, h.Monic)
    (hdvd : ∀ h ∈ S, h ∣ Q) (hQ : Q ≠ 0) :
    ∑ h ∈ S, h.natDegree ≤ Q.natDegree := by
  have hprod : (∏ h ∈ S, h) ∣ Q := Finset.prod_dvd_of_coprime (s := id) hpair hdvd
  have hnd : (∏ h ∈ S, h).natDegree = ∑ h ∈ S, h.natDegree :=
    natDegree_prod_of_monic S id hmon
  have hle := natDegree_le_of_dvd hprod hQ
  rwa [hnd] at hle

end CFSG
