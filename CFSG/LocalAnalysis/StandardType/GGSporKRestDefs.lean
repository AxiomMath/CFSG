module

public import CFSG.LocalAnalysis.StandardType.GGHypThreeSixteenFlat

public section

namespace CFSG.StandardType.SporadicShape

open CFSG CFSG.StandardType CFSG.Assembly CFSG.Blueprint

@[expose] def SporKRestControlsAt {K : Type} [Group K] (x : K) (Y : Subgroup K) : Prop :=
  ∀ g : K, g⁻¹ * x * g ∈ Y → g ∈ Y

@[expose] def SporKRestControls {K : Type} [Group K] (E Y : Subgroup K) : Prop :=
  ∀ e ∈ E, e ≠ 1 → SporKRestControlsAt e Y

@[expose] def SporKRestGenerating {K : Type} [Group K] (p : ℕ) (x : K) : Prop :=
  ∀ Y : Subgroup K, (∃ S : Sylow p K, (S : Subgroup K) ≤ Y) → SporKRestControlsAt x Y → Y = ⊤

@[expose] def SporKRestCover (p : ℕ) (K : Type) [Group K] : Prop :=
  ∀ E : Subgroup K, IsElemAbelian p E → Nat.card E = p ^ 2 →
    ∃ x ∈ E, x ≠ 1 ∧ SporKRestGenerating p x

@[expose] def SporKRestUnmarked (X : Type) [Group X] : Prop :=
  ∀ C : Subgroup (X ⧸ CFSG.pCore 2 X), IsComponentOf C ⊤ →
    ¬ LargeEvenMarking ↥C (fun _ _ _ _ _ _ => True)

@[expose] def SporKRestCoverOrUnmarked (p : ℕ) (K : Type) [Group K] : Prop :=
  ∀ E : Subgroup K, IsElemAbelian p E → Nat.card E = p ^ 2 →
    (∃ x ∈ E, x ≠ 1 ∧ SporKRestGenerating p x) ∨
    (∀ Y : Subgroup K, Y ≠ ⊤ → (∃ S : Sylow p K, (S : Subgroup K) ≤ Y) →
      SporKRestControls E Y → SporKRestUnmarked ↥Y)

@[expose] def SporKRestFi22Exc (K : Type) [Group K] : Prop :=
  ∀ E : Subgroup K, IsElemAbelian 5 E → Nat.card E = 25 →
    ∀ Y : Subgroup K, Y ≠ ⊤ → (∃ S : Sylow 5 K, (S : Subgroup K) ≤ Y) → SporKRestControls E Y →
      ∀ C : Subgroup K, IsComponentOf C Y →
        LieModel (↥C ⧸ Subgroup.center ↥C) .POmegaPlus 4 2 1

end CFSG.StandardType.SporadicShape

end

namespace CFSG.StandardType.SporadicShape

public theorem ggSporKRestOverP_sylow_normalizer_le {K : Type} [Group K] [Finite K] {p : ℕ}
    [Fact p.Prime] {E Y : Subgroup K} (hEp : IsPGroup p E) (hE1 : E ≠ ⊥)
    (S : Sylow p K) (hSY : (S : Subgroup K) ≤ Y) (hctl : SporKRestControls E Y) :
    ∃ S₁ : Sylow p K, E ≤ S₁ ∧ (S₁ : Subgroup K) ≤ Y ∧
      Subgroup.normalizer ((S₁ : Subgroup K) : Set K) ≤ Y := by
  obtain ⟨P, hEP⟩ := hEp.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq K P S
  obtain ⟨⟨e₀, he₀⟩, he₀1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 hE1
  replace he₀1 : e₀ ≠ 1 := fun h => he₀1 (Subtype.ext h)
  have hconj : ∀ x ∈ (P : Subgroup K), g * x * g⁻¹ ∈ Y := by
    intro x hx
    have h := Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) (P : Subgroup K) hx
    rw [← Sylow.coe_subgroup_smul, hg, MulAut.smul_def, MulAut.conj_apply] at h
    exact hSY h
  have hgY : g⁻¹ ∈ Y := hctl e₀ he₀ he₀1 g⁻¹ (by simpa using hconj e₀ (hEP he₀))
  have hPY : (P : Subgroup K) ≤ Y := fun x hx => by
    have := Y.mul_mem (Y.mul_mem hgY (hconj x hx)) (Y.inv_mem hgY)
    simpa [mul_assoc] using this
  refine ⟨P, hEP, hPY, fun n hn => ?_⟩
  have hn' := (Subgroup.mem_normalizer_iff''.1 hn e₀).1 (hEP he₀)
  exact hctl e₀ he₀ he₀1 n (hPY hn')

end CFSG.StandardType.SporadicShape
