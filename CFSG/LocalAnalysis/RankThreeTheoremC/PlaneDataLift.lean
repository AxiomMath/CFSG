module

public import Mathlib.GroupTheory.Sylow
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Exponent
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC

private theorem epd_fact {J P : Type*} [Group J] [Finite J] [Group P] {p : ℕ} [hp : Fact p.Prime]
    (π : J →* P) (hπ : Function.Surjective π) (hpk : ¬ p ∣ Nat.card π.ker)
    (U₀ : Subgroup P) (hcard : Nat.card U₀ = p ^ 2) :
    (Nat.card (U₀.comap π)).factorization p = 2 := by
  rw [ld_card_comap π hπ U₀, hcard]
  have hK : Nat.card π.ker ≠ 0 := Nat.card_pos.ne'
  rw [Nat.factorization_mul hK (pow_ne_zero 2 hp.out.ne_zero), add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpk, hp.out.factorization_pow]
  simp

private theorem epd_exists_sylow {J P : Type*} [Group J] [Finite J] [Group P] {p : ℕ} [Fact p.Prime]
    (π : J →* P) (hπ : Function.Surjective π) (hpk : ¬ p ∣ Nat.card π.ker)
    (U₀ : Subgroup P) (hcard : Nat.card U₀ = p ^ 2) :
    ∃ U : Subgroup J, U ≤ U₀.comap π ∧ Nat.card U = p ^ 2 := by
  obtain ⟨S⟩ : Nonempty (Sylow p (U₀.comap π)) := inferInstance
  refine ⟨(S : Subgroup (U₀.comap π)).map (U₀.comap π).subtype, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rw [Subgroup.card_map_of_injective (U₀.comap π).subtype_injective, S.card_eq_multiplicity,
      epd_fact π hπ hpk U₀ hcard]

theorem exists_plane_data {J P : Type} [Group J] [Finite J] [Group P] {p : ℕ} [Fact p.Prime]
    (π : J →* P) (hπ : Function.Surjective π) (hpk : ¬ p ∣ Nat.card π.ker)
    (U₀ : Subgroup P) (τ₀ σ₀ : P) (hcard : Nat.card U₀ = p ^ 2)
    (hexp : ∀ u ∈ U₀, u ^ p = 1) (hcomm : ∀ u ∈ U₀, ∀ v ∈ U₀, u * v = v * u)
    (hτ : τ₀ ∈ Subgroup.normalizer (U₀ : Set P)) (hτinv : ∀ u ∈ U₀, τ₀ * u * τ₀⁻¹ = u⁻¹)
    (hσ : σ₀ ∈ Subgroup.normalizer (U₀ : Set P))
    (hσ1 : ∀ H : Subgroup P, H ≤ U₀ → Nat.card H = p → ∃ h ∈ H, σ₀ * h * σ₀⁻¹ ∉ H)
    (hσ2 : ∀ H : Subgroup P, H ≤ U₀ → Nat.card H = p →
      ∃ h ∈ H, σ₀ * (σ₀ * h * σ₀⁻¹) * σ₀⁻¹ ∉ H) :
    ∃ (U : Subgroup J) (τ σ : J), Nat.card U = p ^ 2 ∧ (∀ u ∈ U, u ^ p = 1) ∧
      (∀ u ∈ U, ∀ v ∈ U, u * v = v * u) ∧ (∀ u ∈ U, π u = 1 → u = 1) ∧
      τ ∈ Subgroup.normalizer (U : Set J) ∧ (∀ u ∈ U, τ * u * τ⁻¹ = u⁻¹) ∧
      σ ∈ Subgroup.normalizer (U : Set J) ∧
      (∀ H : Subgroup J, H ≤ U → Nat.card H = p → ∃ h ∈ H, σ * h * σ⁻¹ ∉ H) ∧
      (∀ H : Subgroup J, H ≤ U → Nat.card H = p →
        ∃ h ∈ H, σ * (σ * h * σ⁻¹) * σ⁻¹ ∉ H) := by
  obtain ⟨U, hUW, hUcard⟩ := epd_exists_sylow π hπ hpk U₀ hcard
  have hker : ∀ u ∈ U, π u = 1 → u = 1 := ld_inj π hpk U (IsPGroup.of_card hUcard)
  have hinj : ∀ a ∈ U, ∀ b ∈ U, π a = π b → a = b := by
    intro a ha b hb hab
    exact mul_inv_eq_one.1 (hker _ (U.mul_mem ha (U.inv_mem hb)) (by simp [hab]))
  have hUcard' : Nat.card U = p ^ (Nat.card (U₀.comap π)).factorization p := by
    rw [hUcard, epd_fact π hπ hpk U₀ hcard]
  obtain ⟨τ, hτN, hτπ⟩ := RankFourTheoremC.PPointFrobenius.ld_lift π hπ U₀ hcomm U hUW hUcard' τ₀ hτ
  obtain ⟨σ, hσN, hσπ⟩ := RankFourTheoremC.PPointFrobenius.ld_lift π hπ U₀ hcomm U hUW hUcard' σ₀ hσ
  have hmap : ∀ H : Subgroup J, H ≤ U → Nat.card H = p → H.map π ≤ U₀ ∧ Nat.card (H.map π) = p := by
    intro H hHU hHcard
    refine ⟨Subgroup.map_le_iff_le_comap.2 (hHU.trans hUW), ?_⟩
    rw [← hHcard]
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun h : H => (⟨π h, Subgroup.mem_map_of_mem π h.2⟩ : H.map π)) ⟨?_, ?_⟩)
    · intro a b hab
      exact Subtype.ext (hinj a (hHU a.2) b (hHU b.2) (congrArg Subtype.val hab))
    · rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨U, τ, σ, hUcard, ?_, ?_, hker, hτN, ?_, hσN, ?_, ?_⟩
  · intro u hu
    refine hinj _ (U.pow_mem hu p) _ U.one_mem ?_
    rw [map_pow, map_one]
    exact hexp _ (hUW hu)
  · intro u hu v hv
    refine hinj _ (U.mul_mem hu hv) _ (U.mul_mem hv hu) ?_
    rw [map_mul, map_mul]
    exact hcomm _ (hUW hu) _ (hUW hv)
  · intro u hu
    refine hinj _ ((Subgroup.mem_normalizer_iff.1 hτN u).1 hu) _ (U.inv_mem hu) ?_
    rw [hτπ u hu, map_inv]
    exact hτinv _ (hUW hu)
  · intro H hHU hHcard
    obtain ⟨hle, hc⟩ := hmap H hHU hHcard
    obtain ⟨_, ⟨h, hh, rfl⟩, hh'⟩ := hσ1 (H.map π) hle hc
    refine ⟨h, hh, fun hmem => hh' ?_⟩
    have := Subgroup.mem_map_of_mem π hmem
    rwa [hσπ h (hHU hh)] at this
  · intro H hHU hHcard
    obtain ⟨hle, hc⟩ := hmap H hHU hHcard
    obtain ⟨_, ⟨h, hh, rfl⟩, hh'⟩ := hσ2 (H.map π) hle hc
    refine ⟨h, hh, fun hmem => hh' ?_⟩
    have hσhU : σ * h * σ⁻¹ ∈ U := (Subgroup.mem_normalizer_iff.1 hσN h).1 (hHU hh)
    have := Subgroup.mem_map_of_mem π hmem
    rwa [hσπ _ hσhU, hσπ h (hHU hh)] at this

end CFSG.LocalAnalysis.RankThreeTheoremC
