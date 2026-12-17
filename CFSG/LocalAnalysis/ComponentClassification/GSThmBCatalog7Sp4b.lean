module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Blueprint.Catalog
public import CFSG.Foundations.Basic
public import CFSG.LocalAnalysis.ComponentClassification.GSThmB7Basic

public section

namespace CFSG.ComponentClassification.GSThmB

open CFSG Subgroup

@[expose] def CFSp4D : Prop :=
  ∀ (Y : Type) [Group Y] [Finite Y] (p f : ℕ), p.Prime → p ≠ 2 → 1 ≤ f →
    Blueprint.LieModel Y .PSp 2 p f → ∀ t : Y, orderOf t = 2 → ∀ M : Subgroup Y,
      M ≤ centralizer ({t} : Set Y) → IsPComponent 2 (M.subgroupOf (centralizer ({t} : Set Y))) →
      center M = ⊥ → ∀ R : Subgroup Y, Seven.IsSylowIn R (centralizer ({t} : Set Y)) →
        ∃ D₁ : Subgroup Y, D₁ ≤ R ∧ D₁ ≤ centralizer (M : Set Y) ∧
          ∃ T : Sylow 2 ↥M, Nonempty (↥D₁ ≃* ↥(T : Subgroup ↥M))

end CFSG.ComponentClassification.GSThmB

end

namespace CFSG.ComponentClassification.GSThmB.Eight2
open CFSG
open Subgroup
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem isSylowIn_conjugate {S Y : Subgroup X} (hS : Seven.IsSylowIn S Y) (g : X) :
    Seven.IsSylowIn (conjugate S g) (conjugate Y g) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hSY, R, hR⟩ := hS
  have hle : conjugate S g ≤ conjugate Y g := map_mono hSY
  have h1 : Nat.card ↥((conjugate S g).subgroupOf (conjugate Y g)) = Nat.card ↥(conjugate S g) :=
    Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv
  have h2 : Nat.card ↥(conjugate S g) = Nat.card ↥S :=
    card_map_of_injective (MulAut.conj g⁻¹).injective
  have h3 : Nat.card ↥(conjugate Y g) = Nat.card ↥Y :=
    card_map_of_injective (MulAut.conj g⁻¹).injective
  have h4 : Nat.card ↥(S.subgroupOf Y) = Nat.card ↥S :=
    Nat.card_congr (subgroupOfEquivOfLe hSY).toEquiv
  have h5 : Nat.card ↥(R : Subgroup ↥Y) = 2 ^ (Nat.card ↥Y).factorization 2 :=
    R.card_eq_multiplicity
  rw [hR, h4] at h5
  refine ⟨hle, Sylow.ofCard ((conjugate S g).subgroupOf (conjugate Y g)) ?_, rfl⟩
  rw [h1, h2, h3, h5]

end CFSG.ComponentClassification.GSThmB.Eight2
