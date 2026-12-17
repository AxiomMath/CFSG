module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

public section

namespace CFSG

@[expose] def BlocksIrr (G : Type*) [Group G] : Set (G → ℂ) :=
  {χ | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
    (ρ : Representation ℂ G V), ρ.IsIrreducible ∧ ρ.character = χ}

@[expose] def BlocksVChar (G : Type*) [Group G] : AddSubgroup (G → ℂ) :=
  AddSubgroup.closure (BlocksIrr G)

@[expose] def BlocksIsClassFunction {G : Type*} [Group G] (f : G → ℂ) : Prop :=
  ∀ g h : G, f (h * g * h⁻¹) = f g

@[expose] def BlocksBrauerElementary (E : Type*) [Group E] : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ C P : Subgroup E, IsCyclic C ∧ ¬ p ∣ Nat.card C ∧ IsPGroup p P ∧
    (∀ c ∈ C, ∀ u ∈ P, c * u = u * c) ∧ ∀ e : E, ∃ c ∈ C, ∃ u ∈ P, e = c * u

@[expose] def BlocksIsPPart (p : ℕ) {G : Type*} [Group G] (g a : G) : Prop :=
  ∃ b : G, a * b = g ∧ b * a = g ∧ (∃ n : ℕ, orderOf a = p ^ n) ∧ 0 < orderOf b ∧
    Nat.Coprime (orderOf b) p

abbrev BlocksAlgInt : Subalgebra ℤ ℂ := integralClosure ℤ ℂ

@[expose] def BlocksLocalRing (m : Ideal BlocksAlgInt) : Set ℂ :=
  {z | ∃ a b : BlocksAlgInt, b ∉ m ∧ z = (a : ℂ) / (b : ℂ)}

@[expose] def BlocksLocalMaxIdeal (m : Ideal BlocksAlgInt) : Set ℂ :=
  {z | ∃ a b : BlocksAlgInt, a ∈ m ∧ b ∉ m ∧ z = (a : ℂ) / (b : ℂ)}

@[expose] noncomputable def BlocksIdempotentCoeff (G : Type*) [Group G] (A : Set (G → ℂ)) (g : G) : ℂ :=
  ∑ᶠ χ ∈ A, χ 1 / (Nat.card G : ℂ) * χ g⁻¹

@[expose] def BlocksAdmissible (m : Ideal BlocksAlgInt) (G : Type*) [Group G] (A : Set (G → ℂ)) : Prop :=
  A ⊆ BlocksIrr G ∧ ∀ g : G, BlocksIdempotentCoeff G A g ∈ BlocksLocalRing m

@[expose] def BlocksBlockOf (m : Ideal BlocksAlgInt) (G : Type*) [Group G] (χ : G → ℂ) : Set (G → ℂ) :=
  {ψ | ψ ∈ BlocksIrr G ∧ ∀ A : Set (G → ℂ), BlocksAdmissible m G A → (χ ∈ A ↔ ψ ∈ A)}

@[expose] def BlocksIsBlock (m : Ideal BlocksAlgInt) (G : Type*) [Group G] (B : Set (G → ℂ)) : Prop :=
  ∃ χ ∈ BlocksIrr G, B = BlocksBlockOf m G χ

@[expose] def BlocksPrincipalBlock (m : Ideal BlocksAlgInt) (G : Type*) [Group G] : Set (G → ℂ) :=
  BlocksBlockOf m G (fun _ => 1)

@[expose] def BlocksIsCentralR (m : Ideal BlocksAlgInt) {G : Type*} [Group G] (z : G → ℂ) : Prop :=
  (∀ g : G, z g ∈ BlocksLocalRing m) ∧ ∀ g h : G, z (h * g * h⁻¹) = z g

@[expose] noncomputable def BlocksCentralChar {G : Type*} [Group G] (χ z : G → ℂ) : ℂ :=
  (∑ᶠ g : G, z g * χ g) / χ 1

@[expose] noncomputable def BlocksBrauerProj {G : Type*} [Group G] (P H : Subgroup G) (z : G → ℂ) :
    H → ℂ :=
  Set.indicator {h : H | (h : G) ∈ Subgroup.centralizer (P : Set G)} (fun h => z h)

@[expose] def BlocksBrauerCorr (m : Ideal BlocksAlgInt) {G : Type*} [Group G] (P H : Subgroup G)
    (β : Set (H → ℂ)) (B : Set (G → ℂ)) : Prop :=
  ∀ z : G → ℂ, BlocksIsCentralR m z → ∀ χ ∈ B, ∀ ψ ∈ β,
    BlocksCentralChar χ z - BlocksCentralChar ψ (BlocksBrauerProj P H z) ∈ BlocksLocalMaxIdeal m

end CFSG

end

namespace CFSG.BlockSectionOrthogonality.Helpers

public theorem algebraicInteger_mem_localRing (m : Ideal BlocksAlgInt) (hm : m.IsMaximal)
    (integer : BlocksAlgInt) : (integer : ℂ) ∈ BlocksLocalRing m := by
  exact ⟨integer, 1, hm.isPrime.one_notMem, by simp⟩

end CFSG.BlockSectionOrthogonality.Helpers

namespace CFSG.BrauerThirdMainTheorem.Helpers

public theorem localRing_mul (m : Ideal BlocksAlgInt) (hm : m.IsMaximal) {left right : ℂ}
    (hleft : left ∈ BlocksLocalRing m) (hright : right ∈ BlocksLocalRing m) :
    left * right ∈ BlocksLocalRing m := by
  obtain ⟨numLeft, denLeft, hdenLeft, rfl⟩ := hleft
  obtain ⟨numRight, denRight, hdenRight, rfl⟩ := hright
  refine ⟨numLeft * numRight, denLeft * denRight, fun hproduct => ?_, ?_⟩
  · exact (hm.isPrime.mem_or_mem hproduct).elim hdenLeft hdenRight
  · change (numLeft : ℂ) / denLeft * ((numRight : ℂ) / denRight) =
      ((numLeft : ℂ) * numRight) / ((denLeft : ℂ) * denRight)
    exact div_mul_div_comm _ _ _ _

end CFSG.BrauerThirdMainTheorem.Helpers

namespace CFSG.BrauerThirdMainTheorem.Helpers

public theorem localRing_neg (m : Ideal BlocksAlgInt) {value : ℂ}
    (hvalue : value ∈ BlocksLocalRing m) : -value ∈ BlocksLocalRing m := by
  obtain ⟨numerator, denominator, hdenominator, rfl⟩ := hvalue
  exact ⟨-numerator, denominator, hdenominator, by simp [neg_div]⟩

end CFSG.BrauerThirdMainTheorem.Helpers

namespace CFSG.BrauerThirdMainTheorem.Helpers

public theorem denominator_ne_zero (m : Ideal BlocksAlgInt) {denominator : BlocksAlgInt}
    (hdenominator : denominator ∉ m) : (denominator : ℂ) ≠ 0 := by
  intro hzero
  apply hdenominator
  have : denominator = 0 := Subtype.ext hzero
  simpa only [this] using m.zero_mem

end CFSG.BrauerThirdMainTheorem.Helpers

namespace CFSG.PSL2Table
open scoped MatrixGroups
open CFSG
variable (m : Ideal BlocksAlgInt)

public theorem _root_.CFSG.KleinFourBlocks.charP_two_of_two_mem (hm : m.IsMaximal) (h2 : (2 : BlocksAlgInt) ∈ m) :
    CharP (BlocksAlgInt ⧸ m) 2 := by
  have := Ideal.Quotient.nontrivial_iff.mpr hm.ne_top
  rw [CharP.charP_iff_prime_eq_zero Nat.prime_two, ← map_natCast (Ideal.Quotient.mk m) 2,
    Ideal.Quotient.eq_zero_iff_mem]
  exact_mod_cast h2

end CFSG.PSL2Table

namespace CFSG.Wreathed.BrauerWreathedOrder
open scoped Classical ComplexConjugate
open CFSG
variable {G : Type} [Group G] [Fintype G]

public theorem isPPart_one_of_odd {z : G} (hz : Odd (orderOf z)) : BlocksIsPPart 2 z 1 :=
  ⟨z, one_mul z, mul_one z, ⟨0, by simp⟩, orderOf_pos z,
    Nat.coprime_two_right.mpr hz⟩

end CFSG.Wreathed.BrauerWreathedOrder

namespace CFSG.Wreathed
open scoped BigOperators Classical ComplexOrder
variable {G : Type} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]

omit [Fintype G] [N.Normal] in
public theorem blocksIrr_classFunction {K : Type} [Group K] {χ : K → ℂ}
    (hχ : χ ∈ BlocksIrr K) : BlocksIsClassFunction χ := by
  obtain ⟨W, _, _, _, σ, _, rfl⟩ := hχ
  intro g h
  exact Representation.char_conj σ g h

end CFSG.Wreathed

namespace CFSG.LyonsUnitaryFour

public theorem blocksIrr_conj {S : Type} [Group S] {θ : S → ℂ} (hθ : θ ∈ CFSG.BlocksIrr S) (c x : S) :
    θ (c * x * c⁻¹) = θ x := by
  obtain ⟨V, _, _, _, ρ, -, rfl⟩ := hθ
  exact Representation.char_conj ρ x c

end CFSG.LyonsUnitaryFour

namespace CFSG.BlockSectionOrthogonality.Helpers

public theorem integral_mem_localRing (m : Ideal BlocksAlgInt) (hm : m.IsMaximal)
    {value : ℂ} (hvalue : IsIntegral ℤ value) : value ∈ BlocksLocalRing m := by
  exact algebraicInteger_mem_localRing m hm
    ⟨value, (mem_integralClosure_iff ℤ ℂ).mpr hvalue⟩

end CFSG.BlockSectionOrthogonality.Helpers

namespace CFSG.BrauerThirdMainTheorem.Helpers

public theorem localRing_zero (m : Ideal BlocksAlgInt) (hm : m.IsMaximal) :
    (0 : ℂ) ∈ BlocksLocalRing m := by
  simpa using BlockSectionOrthogonality.Helpers.algebraicInteger_mem_localRing m hm 0

end CFSG.BrauerThirdMainTheorem.Helpers

namespace CFSG.BrauerThirdMainTheorem.Helpers

public theorem localRing_one (m : Ideal BlocksAlgInt) (hm : m.IsMaximal) :
    (1 : ℂ) ∈ BlocksLocalRing m := by
  simpa using BlockSectionOrthogonality.Helpers.algebraicInteger_mem_localRing m hm 1

end CFSG.BrauerThirdMainTheorem.Helpers

namespace CFSG.BrauerThirdMainTheorem.Helpers

public theorem localRing_add (m : Ideal BlocksAlgInt) (hm : m.IsMaximal) {left right : ℂ}
    (hleft : left ∈ BlocksLocalRing m) (hright : right ∈ BlocksLocalRing m) :
    left + right ∈ BlocksLocalRing m := by
  obtain ⟨numLeft, denLeft, hdenLeft, rfl⟩ := hleft
  obtain ⟨numRight, denRight, hdenRight, rfl⟩ := hright
  refine ⟨numLeft * denRight + numRight * denLeft, denLeft * denRight,
    fun hproduct => ?_, ?_⟩
  · exact (hm.isPrime.mem_or_mem hproduct).elim hdenLeft hdenRight
  · change (numLeft : ℂ) / denLeft + (numRight : ℂ) / denRight =
      ((numLeft : ℂ) * denRight + (numRight : ℂ) * denLeft) /
        ((denLeft : ℂ) * denRight)
    simpa only [mul_comm] using
      div_add_div (numLeft : ℂ) (numRight : ℂ)
        (denominator_ne_zero m hdenLeft) (denominator_ne_zero m hdenRight)

end CFSG.BrauerThirdMainTheorem.Helpers

namespace CFSG.BrauerThirdMainTheorem.Helpers

public theorem localRing_sum (m : Ideal BlocksAlgInt) (hm : m.IsMaximal) {index : Type*}
    (indices : Finset index) (values : index → ℂ)
    (hvalues : ∀ entry ∈ indices, values entry ∈ BlocksLocalRing m) :
    (∑ entry ∈ indices, values entry) ∈ BlocksLocalRing m := by
  classical
  induction indices using Finset.induction_on with
  | empty => simpa using localRing_zero m hm
  | @insert entry indices hentry hinduction =>
      rw [Finset.sum_insert hentry]
      exact localRing_add m hm (hvalues entry (Finset.mem_insert_self entry indices))
        (hinduction (fun other hother => hvalues other (Finset.mem_insert_of_mem hother)))

end CFSG.BrauerThirdMainTheorem.Helpers

namespace CFSG.BrauerThirdMainTheorem.Helpers

public theorem localRing_sub (m : Ideal BlocksAlgInt) (hm : m.IsMaximal) {left right : ℂ}
    (hleft : left ∈ BlocksLocalRing m) (hright : right ∈ BlocksLocalRing m) :
    left - right ∈ BlocksLocalRing m := by
  simpa only [sub_eq_add_neg] using localRing_add m hm hleft (localRing_neg m hright)

end CFSG.BrauerThirdMainTheorem.Helpers
