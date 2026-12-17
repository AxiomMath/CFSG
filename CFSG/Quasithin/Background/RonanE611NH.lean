module

public import CFSG.Quasithin.Background.RonanE611Aux
public import CFSG.Quasithin.Background.RonanE611Gen
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.FieldTheory.Normal.Defs_2

public section

namespace CFSG.Quasithin.RonanE611

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique
open scoped commutatorElement

section Conj

variable {G : Type} [Group G]

theorem mem_normalizer_of_centralizes {U : Subgroup G} {g : G} (hg : ∀ u ∈ U, g * u = u * g)
    (hg' : ∀ u ∈ U, g⁻¹ * u = u * g⁻¹) : g ∈ Subgroup.normalizer (U : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro u
  constructor
  · intro hu
    rw [hg u hu]
    simpa using hu
  · intro hu
    have h1 := hg' _ hu
    rw [show g⁻¹ * (g * u * g⁻¹) = u * g⁻¹ by group] at h1
    have h3 : u = g * u * g⁻¹ := mul_right_cancel h1
    rw [h3]
    exact hu

end Conj

section Main

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem normalizer_le_of_lin {H L S V U W : Subgroup G}
    (hHL : H ≤ Subgroup.normalizer (L : Set G)) (hHU : ∀ g ∈ H, ∀ u ∈ U, g * u = u * g)
    (hsup : U ⊔ W = V)
    (hD : ⁅centerOf S, L ⊓ Subgroup.normalizer (S : Set G)⁆ = W) {g : G} (hgH : g ∈ H)
    (hgS : g ∈ Subgroup.normalizer (S : Set G)) : g ∈ Subgroup.normalizer (V : Set G) := by
  have hgL := hHL hgH
  have hgW : g ∈ Subgroup.normalizer (W : Set G) := by
    rw [← hD]
    exact mem_normalizer_commutator_of_mem (H13.C23.mem_normalizer_centerOf hgS)
      (mem_normalizer_inf_normalizer hgL hgS)
  have hgU : g ∈ Subgroup.normalizer (U : Set G) :=
    mem_normalizer_of_centralizes (hHU g hgH) (hHU g⁻¹ (H.inv_mem hgH))
  rw [← hsup]
  exact mem_normalizer_sup_of_mem hgU hgW

theorem normalizer_le_of_two_roots {H L S Q V U W W₁ W₂ : Subgroup G}
    (hHL : H ≤ Subgroup.normalizer (L : Set G)) (hHU : ∀ g ∈ H, ∀ u ∈ U, g * u = u * g)
    (hsup : U ⊔ W = V) (hQ : IsSylowTwoOf Q (H ⊓ Subgroup.normalizer (S : Set G)))
    (hQW : Q ≤ Subgroup.normalizer (W : Set G))
    (hroots : ∀ W' : Subgroup G, W' ≤ S → (∀ w ∈ W', ∀ s ∈ S, w * s = s * w) →
      (∀ b ∈ L ⊓ Subgroup.normalizer (S : Set G), ∀ w ∈ W', b * w * b⁻¹ ∈ W') →
      Nat.card W' = Nat.card W → W' = W₁ ∨ W' = W₂)
    (hWS : W ≤ S) (hWc : ∀ w ∈ W, ∀ s ∈ S, w * s = s * w)
    (hBW : ∀ b ∈ L ⊓ Subgroup.normalizer (S : Set G), ∀ w ∈ W, b * w * b⁻¹ ∈ W) {g : G}
    (hgH : g ∈ H) (hgS : g ∈ Subgroup.normalizer (S : Set G)) :
    g ∈ Subgroup.normalizer (V : Set G) := by
  have hN : H ⊓ Subgroup.normalizer (S : Set G) ≤ Subgroup.normalizer (W : Set G) := by
    refine normalizes_of_odd_index hQ hQW (W₁ := W₁) (W₂ := W₂) fun g' hg' => ?_
    have hg'H : g' ∈ H := (Subgroup.mem_inf.1 hg').1
    have hg'S : g' ∈ Subgroup.normalizer (S : Set G) := (Subgroup.mem_inf.1 hg').2
    have hg'L := hHL hg'H
    have hinvS : g'⁻¹ ∈ Subgroup.normalizer (S : Set G) := Subgroup.inv_mem _ hg'S
    have hinvL : g'⁻¹ ∈ Subgroup.normalizer (L : Set G) := Subgroup.inv_mem _ hg'L
    refine hroots _ ?_ ?_ ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact (Subgroup.mem_normalizer_iff.1 hg'S w).1 (hWS hw)
    · rintro _ ⟨w, hw, rfl⟩ s hs
      have hs' : g'⁻¹ * s * g'⁻¹⁻¹ ∈ S := (Subgroup.mem_normalizer_iff.1 hinvS s).1 hs
      have h1 := hWc w hw _ hs'
      show g' * w * g'⁻¹ * s = s * (g' * w * g'⁻¹)
      calc g' * w * g'⁻¹ * s = g' * (w * (g'⁻¹ * s * g')) * g'⁻¹ := by group
        _ = g' * ((g'⁻¹ * s * g') * w) * g'⁻¹ := by
          rw [show g'⁻¹ * s * g'⁻¹⁻¹ = g'⁻¹ * s * g' by group] at h1
          rw [h1]
        _ = s * (g' * w * g'⁻¹) := by group
    · rintro b hb _ ⟨w, hw, rfl⟩
      have hb' : g'⁻¹ * b * g'⁻¹⁻¹ ∈ L ⊓ Subgroup.normalizer (S : Set G) :=
        (Subgroup.mem_normalizer_iff.1 (mem_normalizer_inf_normalizer hinvL hinvS) b).1 hb
      have h1 := hBW _ hb' w hw
      refine ⟨_, h1, ?_⟩
      show g' * (g'⁻¹ * b * g'⁻¹⁻¹ * w * (g'⁻¹ * b * g'⁻¹⁻¹)⁻¹) * g'⁻¹ = b * (g' * w * g'⁻¹) * b⁻¹
      group
    · exact Subgroup.card_map_of_injective (MulEquiv.injective _)
  have hgW : g ∈ Subgroup.normalizer (W : Set G) := hN (Subgroup.mem_inf.2 ⟨hgH, hgS⟩)
  have hgU : g ∈ Subgroup.normalizer (U : Set G) :=
    mem_normalizer_of_centralizes (hHU g hgH) (hHU g⁻¹ (H.inv_mem hgH))
  rw [← hsup]
  exact mem_normalizer_sup_of_mem hgU hgW

end Main

end CFSG.Quasithin.RonanE611
