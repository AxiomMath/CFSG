module

public import CFSG.LocalAnalysis.SignalizerFunctor.SignalizerFactorization
public import CFSG.SignalizerFunctorTheorem.Glauberman.Basic

namespace CFSG.SignalizerFunctorTheorem.Glauberman
open CFSG.Open
open CFSG.SignalizerFunctor.Helpers
variable {G : Type*} [Group G] [Finite G] {p : ℕ} {A : Subgroup G} {θ : Subgroup G → Subgroup G}

public theorem Setting.normalizerCompletion_spec (h : Setting p A θ) {X : Subgroup G} (hX0 : X ≠ ⊥)
    (hX : solvableSignalizerCompatible p 1 A θ X) :
    solvableSignalizerCompatible p 1 A θ (signalizerNormalizerCompletion p 1 A θ X) ∧
      X ≤ signalizerNormalizerCompletion p 1 A θ X ∧
      signalizerNormalizerCompletion p 1 A θ X ≤ Subgroup.normalizer (X : Set G) ∧
      ∀ Y : Subgroup G, signalizerCompatible p 1 A θ Y → Y ≤ Subgroup.normalizer (X : Set G) →
        Y ≤ signalizerNormalizerCompletion p 1 A θ X := by
  have hcomplete := h.locallyComplete.1 X hX0 hX
  have hctrl := signalizer_normalizer_completion_control p 1 h.prime A X h.elementary
    h.large_two θ h.conditions.coprime hX.1 hcomplete.1
  exact ⟨hcomplete, hctrl.2.1, iSup_le fun _ => iSup_le fun _ => inf_le_right, hctrl.2.2.2⟩

end CFSG.SignalizerFunctorTheorem.Glauberman

namespace CFSG.SignalizerFunctorTheorem.Glauberman
open CFSG.Open
open CFSG.SignalizerFunctor.Helpers
variable {G : Type*} [Group G] [Finite G] {p : ℕ} {A : Subgroup G} {θ : Subgroup G → Subgroup G}

public theorem Setting.prime_support (h : Setting p A θ) {X : Subgroup G}
    (hX : signalizerCompatible p 1 A θ X) {ℓ : ℕ} (hℓ : ℓ.Prime) (hd : ℓ ∣ Nat.card X) :
    ℓ = 2 ∨ ℓ = 3 := by
  obtain ⟨S, hS, hdiv⟩ := signalizer_compatible_prime_support p 1 ℓ h.prime hℓ A h.elementary
    h.large_two θ h.conditions.coprime X hX hd
  have hmem : ℓ ∈ signalizerSpectrum p 1 A θ := ⟨hℓ, S, hS, hdiv⟩
  rw [h.spectrum] at hmem
  simpa using hmem

end CFSG.SignalizerFunctorTheorem.Glauberman
