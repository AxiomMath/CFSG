module

public import Mathlib.GroupTheory.Sylow

public section

open scoped Pointwise

namespace CFSG.HardMathSupport.Solomon.Coordinator

theorem exists_sylow_fixed_of_pGroup {G : Type*} [Group G] [Finite G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {B E : Subgroup G} (hB : IsPGroup q B) (hBE : B ≤ Subgroup.normalizer (E : Set G))
    (hq : ¬ q ∣ Nat.card E) :
    ∃ P : Sylow p E, ∀ b ∈ B, ∀ x ∈ (P : Subgroup E), b * (x : G) * b⁻¹ ∈ (P : Subgroup E).map E.subtype := by
  let φ : B →* MulAut E := (Subgroup.normalizerMonoidHom E).comp (Subgroup.inclusion hBE)
  let _ : MulDistribMulAction B E := MulDistribMulAction.compHom E φ
  have hdvd : Nat.card (Sylow p E) ∣ Nat.card E :=
    (Sylow.card_dvd_index (p := p) (Sylow.nonempty (p := p) (G := E)).some).trans (Subgroup.index_dvd_card _)
  obtain ⟨P, hP⟩ := hB.nonempty_fixed_point_of_prime_not_dvd_card (α := Sylow p E)
    (fun h => hq (h.trans hdvd))
  refine ⟨P, fun b hb x hx => ?_⟩
  have h1 : (⟨b, hb⟩ : B) • P = P := hP ⟨b, hb⟩
  have h2 : (⟨b, hb⟩ : B) • (P : Subgroup E) = P := congrArg (fun T : Sylow p E => (T : Subgroup E)) h1
  have h3 : φ ⟨b, hb⟩ x ∈ (P : Subgroup E) := by
    rw [← h2]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hx
  exact ⟨_, h3, by simp [φ]⟩

end CFSG.HardMathSupport.Solomon.Coordinator
