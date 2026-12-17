module

public import CFSG.LocalAnalysis.StandardType.F4ExplicitPos.FiniteCountsPart1
import CFSG.Mathlib.GroupTheory.PGroup

@[expose] public section

public noncomputable section

namespace CFSG.StandardType.F4ExplicitPos.FiniteCounts
open CFSG CFSG.Blueprint.Chevalley CFSG.LieType CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
open CFSG.HardMathSupport.Timmesfeld.Torality
open CFSG.StandardType.F4ExplicitPos.BruhatNo117 CFSG.StandardType.F4ExplicitPos.BruhatUnique
  CFSG.StandardType.F4ExplicitPos.FamilyPosition CFSG.StandardType.F4ExplicitPos.PositiveNo117
open scoped Pointwise
variable {K : Type} [Field K] {ι : Type}

theorem f4_exists_conj_le_monomial_of_isPGroup
    [Finite K] {r : ℕ} [hr : Fact r.Prime]
    (hqr : ¬ r ∣ Nat.card K) {M : ℕ} (hqM : Nat.card K ≡ 1 [MOD r ^ M])
    (hW : ¬ r ^ M ∣ Nat.card (WeylGroup Tag.F4)) {A : Subgroup (ModGL Tag.F4 K)}
    (hA : A ≤ adjointGroup Tag.F4 K) (hAp : IsPGroup r A) :
    ∃ u ∈ adjointGroup Tag.F4 K, ∀ x ∈ A,
      u * x * u⁻¹ ∈ monomialSubgroup Tag.F4 K := by
  have := finite_modGL (τ := Tag.F4) (K := K)
  exact exists_conj_le_of_isPGroup_of_not_dvd_relIndex hA hAp
    (f4_not_dvd_relIndex_monomial hqr hqM hW)

theorem f4_exists_conj_le_monomial_of_isPGroup_family
    [Finite K]
    (a : ι → Fin Tag.F4.rank → Kˣ) {r : ℕ} [hr : Fact r.Prime]
    (hqr : ¬ r ∣ Nat.card K) {M : ℕ} (hqM : Nat.card K ≡ 1 [MOD r ^ M])
    (hW : ¬ r ^ M ∣ Nat.card (WeylGroup Tag.F4)) {A : Subgroup (ModGL Tag.F4 K)}
    (hA : A ≤ familyCentralizer Tag.F4 K a) (hAp : IsPGroup r A) :
    ∃ u ∈ familyCentralizer Tag.F4 K a, ∀ x ∈ A,
      u * x * u⁻¹ ∈ familyCentralizer Tag.F4 K a ⊓ monomialSubgroup Tag.F4 K := by
  have := finite_modGL (τ := Tag.F4) (K := K)
  exact exists_conj_le_of_isPGroup_of_not_dvd_relIndex hA hAp
    (f4_not_dvd_relIndex_familyCentralizer a hqr hqM hW)

end CFSG.StandardType.F4ExplicitPos.FiniteCounts

end

end
