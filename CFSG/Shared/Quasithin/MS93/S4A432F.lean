module

public import CFSG.Quasithin.MS93.ML3Facts
import CFSG.Quasithin.MS93.S4A432F

namespace CFSG.Quasithin.MS93.S4A.X441
open CFSG.Quasithin
open CFSG.Quasithin.MS93
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement Matrix
variable {F : Type} [Field F]

public theorem card_dual_fix_le [Finite F] {A : Subgroup (SL3 F)}
    (hA : 2 ≤ Module.finrank F (commN A)) (S : Set (Fin 3 → F))
    (hS : ∀ y ∈ S, ∀ g ∈ A, dualMat g *ᵥ y = y) : Nat.card S ≤ Nat.card F := by
  by_cases h0 : ∀ y ∈ S, y = 0
  · have hsub : S ⊆ {0} := fun y hy => h0 y hy
    calc Nat.card S ≤ Nat.card ({0} : Set (Fin 3 → F)) :=
          Nat.card_mono (Set.finite_singleton 0) hsub
      _ = 1 := Nat.card_unique
      _ ≤ Nat.card F := Nat.card_pos
  push Not at h0
  obtain ⟨y₀, hy₀S, hy₀⟩ := h0
  have h₀ : commN A ≤ orthN y₀ := commN_le_orthN (hS y₀ hy₀S)
  have hP : Module.finrank F (commN A) = 2 := by
    have h1 := Submodule.finrank_mono h₀
    have h2 : Module.finrank F (orthN y₀) < 3 := by
      have := Submodule.finrank_lt (orthN_ne_top hy₀)
      rwa [Module.finrank_fin_fun] at this
    omega
  have hsub : S ⊆ (Submodule.span F {y₀} : Set (Fin 3 → F)) := fun y hy =>
    mem_span_of_le_orthN hP hy₀ h₀ (commN_le_orthN (hS y hy))
  calc Nat.card S ≤ Nat.card (Submodule.span F {y₀} : Set (Fin 3 → F)) :=
        Nat.card_mono (Set.toFinite _) hsub
    _ = Nat.card F := by
        change Nat.card ↥(Submodule.span F {y₀}) = Nat.card F
        rw [Module.natCard_eq_pow_finrank (K := F), finrank_span_singleton hy₀, pow_one]

end CFSG.Quasithin.MS93.S4A.X441
