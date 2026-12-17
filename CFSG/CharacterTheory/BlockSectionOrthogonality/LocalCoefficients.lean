module

public import CFSG.CharacterTheory.Blocks.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar

public section

open CFSG
namespace CFSG.BlockSectionOrthogonality.Helpers

@[expose] def localCoefficientSubring (m : Ideal BlocksAlgInt) (hm : m.IsMaximal) : Subring ℂ where
  carrier := BlocksLocalRing m
  zero_mem' := BrauerThirdMainTheorem.Helpers.localRing_zero m hm
  one_mem' := BrauerThirdMainTheorem.Helpers.localRing_one m hm
  add_mem' := BrauerThirdMainTheorem.Helpers.localRing_add m hm
  mul_mem' := BrauerThirdMainTheorem.Helpers.localRing_mul m hm
  neg_mem' := BrauerThirdMainTheorem.Helpers.localRing_neg m

@[simp] theorem mem_localCoefficientSubring (m : Ideal BlocksAlgInt) (hm : m.IsMaximal)
    (value : ℂ) : value ∈ localCoefficientSubring m hm ↔ value ∈ BlocksLocalRing m :=
  Iff.rfl

theorem localCoefficient_fraction_isUnit (m : Ideal BlocksAlgInt) (hm : m.IsMaximal)
    (numerator denominator : BlocksAlgInt) (hdenominator : denominator ∉ m)
    (hnumerator : numerator ∉ m) :
    IsUnit (⟨(numerator : ℂ) / (denominator : ℂ),
      ⟨numerator, denominator, hdenominator, rfl⟩⟩ : localCoefficientSubring m hm) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨⟨(denominator : ℂ) / (numerator : ℂ),
    ⟨denominator, numerator, hnumerator, rfl⟩⟩, ?_⟩
  apply Subtype.ext
  change (numerator : ℂ) / (denominator : ℂ) *
    ((denominator : ℂ) / (numerator : ℂ)) = 1
  field_simp [BrauerThirdMainTheorem.Helpers.denominator_ne_zero m hnumerator,
    BrauerThirdMainTheorem.Helpers.denominator_ne_zero m hdenominator]

theorem localCoefficient_fraction_not_isUnit (m : Ideal BlocksAlgInt) (hm : m.IsMaximal)
    (numerator denominator : BlocksAlgInt) (hdenominator : denominator ∉ m)
    (hnumerator : numerator ∈ m) :
    ¬ IsUnit (⟨(numerator : ℂ) / (denominator : ℂ),
      ⟨numerator, denominator, hdenominator, rfl⟩⟩ : localCoefficientSubring m hm) := by
  intro hUnit
  obtain ⟨inverse, hInverse⟩ := isUnit_iff_exists_inv.mp hUnit
  rcases inverse.property with ⟨inverseNumerator, inverseDenominator, hInverseDenominator,
    hInverseValue⟩
  have hComplex := congrArg (fun value : localCoefficientSubring m hm => (value : ℂ)) hInverse
  change (numerator : ℂ) / (denominator : ℂ) * (inverse : ℂ) = 1 at hComplex
  rw [hInverseValue, div_mul_div_comm] at hComplex
  have hProduct : numerator * inverseNumerator = denominator * inverseDenominator := by
    apply Subtype.ext
    have hDenominator : (denominator : ℂ) * (inverseDenominator : ℂ) ≠ 0 :=
      mul_ne_zero (BrauerThirdMainTheorem.Helpers.denominator_ne_zero m hdenominator)
        (BrauerThirdMainTheorem.Helpers.denominator_ne_zero m hInverseDenominator)
    have hCross := (div_eq_iff hDenominator).mp hComplex
    simpa only [one_mul, Subalgebra.coe_mul] using hCross
  have hInIdeal : numerator * inverseNumerator ∈ m := m.mul_mem_right _ hnumerator
  rw [hProduct] at hInIdeal
  rcases hm.isPrime.mem_or_mem hInIdeal with hImpossible | hImpossible
  · exact hdenominator hImpossible
  · exact hInverseDenominator hImpossible

instance localCoefficient_isLocalRing (m : Ideal BlocksAlgInt) (hm : m.IsMaximal) :
    IsLocalRing (localCoefficientSubring m hm) := by
  classical
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro value
  rcases value.property with ⟨numerator, denominator, hdenominator, hValue⟩
  by_cases hnumerator : numerator ∈ m
  · right
    have hDifference : denominator - numerator ∉ m := by
      intro hInIdeal
      apply hdenominator
      have := m.add_mem hInIdeal hnumerator
      simpa using this
    have hUnit := localCoefficient_fraction_isUnit m hm (denominator - numerator)
      denominator hdenominator hDifference
    convert hUnit using 1
    apply Subtype.ext
    change 1 - (value : ℂ) = ((denominator - numerator : BlocksAlgInt) : ℂ) /
      (denominator : ℂ)
    rw [hValue]
    push_cast
    field_simp [BrauerThirdMainTheorem.Helpers.denominator_ne_zero m hdenominator]
  · left
    have hUnit := localCoefficient_fraction_isUnit m hm numerator denominator
      hdenominator hnumerator
    convert hUnit using 1
    exact Subtype.ext hValue

theorem localCoefficient_natCast_not_isUnit (m : Ideal BlocksAlgInt) (hm : m.IsMaximal)
    (prime : ℕ) (hprimeMem : (prime : BlocksAlgInt) ∈ m) :
    ¬ IsUnit (prime : localCoefficientSubring m hm) := by
  have hNotUnit := localCoefficient_fraction_not_isUnit m hm (prime : BlocksAlgInt) 1
    hm.isPrime.one_notMem hprimeMem
  have hEqual : (prime : localCoefficientSubring m hm) =
      ⟨((prime : BlocksAlgInt) : ℂ) / ((1 : BlocksAlgInt) : ℂ),
        ⟨(prime : BlocksAlgInt), 1, hm.isPrime.one_notMem, rfl⟩⟩ := by
    apply Subtype.ext
    simp
  rw [hEqual]
  exact hNotUnit

theorem localCoefficient_residue_charP (m : Ideal BlocksAlgInt) (hm : m.IsMaximal)
    (prime : ℕ) (hprime : prime.Prime) (hprimeMem : (prime : BlocksAlgInt) ∈ m) :
    CharP (IsLocalRing.ResidueField (localCoefficientSubring m hm)) prime := by
  apply (CharP.charP_iff_prime_eq_zero hprime).mpr
  have hZero : IsLocalRing.residue (localCoefficientSubring m hm)
      (prime : localCoefficientSubring m hm) = 0 := by
    by_contra hNonzero
    exact localCoefficient_natCast_not_isUnit m hm prime hprimeMem
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hNonzero)
  simpa using hZero

theorem localCoefficient_root_residue_eq_one (m : Ideal BlocksAlgInt) (hm : m.IsMaximal)
    (prime : ℕ) (hprime : prime.Prime) (hprimeMem : (prime : BlocksAlgInt) ∈ m)
    (root : localCoefficientSubring m hm) (hroot : root ^ prime = 1) :
    IsLocalRing.residue (localCoefficientSubring m hm) root = 1 := by
  let := localCoefficient_residue_charP m hm prime hprime hprimeMem
  let : Fact prime.Prime := ⟨hprime⟩
  have hPower : (IsLocalRing.residue (localCoefficientSubring m hm) root - 1) ^ prime = 0 := by
    rw [sub_pow_char, ← map_pow, hroot, map_one, one_pow, sub_self]
  exact sub_eq_zero.mp ((pow_eq_zero_iff hprime.ne_zero).mp hPower)

end CFSG.BlockSectionOrthogonality.Helpers
