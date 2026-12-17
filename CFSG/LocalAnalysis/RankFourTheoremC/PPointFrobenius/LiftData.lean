module

public import CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius.HypDefs
public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Exponent
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius

private theorem ld_fact {J P : Type*} [Group J] [Finite J] [Group P] {p : ℕ} [hp : Fact p.Prime]
    (π : J →* P) (hπ : Function.Surjective π) (hpk : ¬ p ∣ Nat.card π.ker)
    (U₀ : Subgroup P) {n : ℕ} (hcard : Nat.card U₀ = p ^ n) :
    (Nat.card (U₀.comap π)).factorization p = n := by
  rw [ld_card_comap π hπ U₀, hcard]
  have hK : Nat.card π.ker ≠ 0 := Nat.card_pos.ne'
  rw [Nat.factorization_mul hK (pow_ne_zero n hp.out.ne_zero), add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpk, hp.out.factorization_pow]
  simp

private theorem ld_exists_sylow {J P : Type*} [Group J] [Finite J] [Group P] {p : ℕ}
    [Fact p.Prime] (π : J →* P) (hπ : Function.Surjective π) (hpk : ¬ p ∣ Nat.card π.ker)
    (U₀ : Subgroup P) {n : ℕ} (hcard : Nat.card U₀ = p ^ n) :
    ∃ U : Subgroup J, U ≤ U₀.comap π ∧ Nat.card U = p ^ n := by
  obtain ⟨S⟩ : Nonempty (Sylow p (U₀.comap π)) := inferInstance
  refine ⟨(S : Subgroup (U₀.comap π)).map (U₀.comap π).subtype, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rw [Subgroup.card_map_of_injective (U₀.comap π).subtype_injective, S.card_eq_multiplicity,
      ld_fact π hπ hpk U₀ hcard]

theorem exists_hyperplane_data {J P : Type} [Group J] [Finite J] [Group P] {p : ℕ} [Fact p.Prime]
    {n : ℕ} (π : J →* P) (hπ : Function.Surjective π) (hpk : ¬ p ∣ Nat.card π.ker)
    (U₀ : Subgroup P) (σ₀ : P) (hcard : Nat.card U₀ = p ^ n) (hexp : ∀ u ∈ U₀, u ^ p = 1)
    (hcomm : ∀ u ∈ U₀, ∀ v ∈ U₀, u * v = v * u) (hσ : MovesHyperplanes p U₀ σ₀) :
    ∃ (U : Subgroup J) (σ : J), Nat.card U = p ^ n ∧ (∀ u ∈ U, u ^ p = 1) ∧
      (∀ u ∈ U, ∀ v ∈ U, u * v = v * u) ∧ (∀ u ∈ U, π u = 1 → u = 1) ∧
      MovesHyperplanes p U σ := by
  obtain ⟨U, hUW, hUcard⟩ := ld_exists_sylow π hπ hpk U₀ hcard
  have hker : ∀ u ∈ U, π u = 1 → u = 1 := ld_inj π hpk U (IsPGroup.of_card hUcard)
  have hinj : ∀ a ∈ U, ∀ b ∈ U, π a = π b → a = b := by
    intro a ha b hb hab
    exact mul_inv_eq_one.1 (hker _ (U.mul_mem ha (U.inv_mem hb)) (by simp [hab]))
  have hUcard' : Nat.card U = p ^ (Nat.card (U₀.comap π)).factorization p := by
    rw [hUcard, ld_fact π hπ hpk U₀ hcard]
  obtain ⟨σ, hσN, hσπ⟩ := ld_lift π hπ U₀ hcomm U hUW hUcard' σ₀ hσ.1
  have hpow : ∀ k : ℕ, ∀ u ∈ U, σ ^ k * u * (σ ^ k)⁻¹ ∈ U ∧
      π (σ ^ k * u * (σ ^ k)⁻¹) = σ₀ ^ k * π u * (σ₀ ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro u hu; simp [hu]
    | succ k ih =>
      intro u hu
      obtain ⟨hv, hπv⟩ := ih u hu
      have hsucc : σ ^ (k + 1) * u * (σ ^ (k + 1))⁻¹ = σ * (σ ^ k * u * (σ ^ k)⁻¹) * σ⁻¹ := by
        simp only [pow_succ', mul_inv_rev, mul_assoc]
      rw [hsucc]
      refine ⟨(Subgroup.mem_normalizer_iff.1 hσN _).1 hv, ?_⟩
      rw [hσπ _ hv, hπv, pow_succ' σ₀ k]
      simp only [mul_inv_rev, mul_assoc]
  have hmapcard : ∀ H : Subgroup J, H ≤ U → Nat.card (H.map π) = Nat.card H := by
    intro H hHU
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun h : H => (⟨π h, Subgroup.mem_map_of_mem π h.2⟩ : H.map π)) ⟨?_, ?_⟩)
    · intro a b hab
      exact Subtype.ext (hinj a (hHU a.2) b (hHU b.2) (congrArg Subtype.val hab))
    · rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨U, σ, hUcard, ?_, ?_, hker, ⟨hσN, ?_⟩⟩
  · intro u hu
    refine hinj _ (U.pow_mem hu p) _ U.one_mem ?_
    rw [map_pow, map_one]
    exact hexp _ (hUW hu)
  · intro u hu v hv
    refine hinj _ (U.mul_mem hu hv) _ (U.mul_mem hv hu) ?_
    rw [map_mul, map_mul]
    exact hcomm _ (hUW hu) _ (hUW hv)
  · intro j hj1 hj3 H hHU hHcard
    have hHle : H.map π ≤ U₀ := Subgroup.map_le_iff_le_comap.2 (hHU.trans hUW)
    have hH' : Nat.card U₀ = p * Nat.card (H.map π) := by
      rw [hmapcard H hHU, ← hHcard, hcard, hUcard]
    obtain ⟨_, ⟨h, hh, rfl⟩, hh'⟩ := hσ.2 j hj1 hj3 (H.map π) hHle hH'
    refine ⟨h, hh, fun hmem => hh' ?_⟩
    have := Subgroup.mem_map_of_mem π hmem
    rwa [(hpow j h (hHU hh)).2] at this

end CFSG.LocalAnalysis.RankFourTheoremC.PPointFrobenius
