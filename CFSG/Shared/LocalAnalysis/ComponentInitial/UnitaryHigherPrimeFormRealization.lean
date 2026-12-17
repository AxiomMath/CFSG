module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherPrimeForm
import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherPrimeFormRealization
import CFSG.Mathlib.Algebra.Ring.Parity

namespace CFSG.SeitzReduction.UnitaryPilot
open Subgroup
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.ComponentClassification
variable {f : ℕ} {K : Type} [Field K] {n : ℕ} (h : UnitaryFieldData 2 f K)

public theorem mem_inner_of_mem_primeFormD_of_pow (C : GL (Fin n) K)
    {β : MulAut (primeFormP h (C : Matrix (Fin n) (Fin n) K))}
    (hβD : β ∈ primeFormD h (C : Matrix (Fin n) (Fin n) K)) {k : ℕ} (hβk : β ^ 2 ^ k = 1) :
    β ∈ inner (primeFormP h (C : Matrix (Fin n) (Fin n) K)) := by
  set D := primeFormD h (C : Matrix (Fin n) (Fin n) K) with hD
  set I := (inner (primeFormP h (C : Matrix (Fin n) (Fin n) K))).subgroupOf D with hI
  set x : D ⧸ I := ((⟨β, hβD⟩ : D) : D ⧸ I) with hx
  have h1 : orderOf x ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one (by
    rw [hx, ← QuotientGroup.mk_pow]
    have : (⟨β, hβD⟩ : D) ^ 2 ^ k = 1 := Subtype.ext (by
      rw [SubgroupClass.coe_pow, hβk, OneMemClass.coe_one])
    rw [this, QuotientGroup.mk_one])
  have h2 : orderOf x ∣ 2 ^ f + 1 :=
    (orderOf_dvd_natCard x).trans (card_primeFormD_quotient_dvd h C)
  have hcop : Nat.Coprime (2 ^ k) (2 ^ f + 1) :=
    Nat.Coprime.pow_left _ ((Nat.coprime_two_left).2 (odd_two_pow_add_one_of_pos h.one_le))
  have h3 : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hcop h1 h2
  rw [orderOf_eq_one_iff, hx, QuotientGroup.eq_one_iff, hI, mem_subgroupOf] at h3
  exact h3

end CFSG.SeitzReduction.UnitaryPilot
