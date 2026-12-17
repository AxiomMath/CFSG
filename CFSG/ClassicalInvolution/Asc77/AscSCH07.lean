module

public import CFSG.ClassicalInvolution.Asc77.AscSCH06
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.SetTheory.Cardinal.Finite_5

public section

namespace CFSG.ClassicalInvolution.Asc77.SCH

open scoped commutatorElement

variable {E J : Type*} [Group E] [Group J]

theorem ker_eq_bot_of_blocks {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) [Finite E] [Group.IsPerfect E]
    (π : E →* J) (hπ : Function.Surjective π) (hC : π.ker ≤ Subgroup.center E)
    (hCp : IsPGroup p π.ker) {G₁ : Type*} [Group G₁] [Finite G₁] (ι₁ ι₂ : G₁ →* J)
    (hι₁ : Function.Injective ι₁) (hι₂ : Function.Injective ι₂)
    (hcomm : ∀ a b, ι₁ a * ι₂ b = ι₂ b * ι₁ a) (hdisj : ∀ a b, ι₁ a = ι₂ b → ι₁ a = 1)
    (w : J) (hw₁ : ∀ a, w * ι₁ a * w⁻¹ = ι₂ a) (hw₂ : ∀ a, w * ι₂ a * w⁻¹ = ι₁ a)
    (t : G₁) (hord : (Nat.card J).factorization p ≤
      2 * (Nat.card (Subgroup.zpowers t)).factorization p) :
    π.ker = ⊥ := by
  classical
  have hJ : Finite J := Finite.of_surjective π hπ
  set A₁ : Subgroup J := (Subgroup.zpowers t).map ι₁ with hA₁
  set A₂ : Subgroup J := (Subgroup.zpowers t).map ι₂ with hA₂
  have hc1 : Nat.card A₁ = Nat.card (Subgroup.zpowers t) :=
    Subgroup.card_map_of_injective hι₁
  have hc2 : Nat.card A₂ = Nat.card (Subgroup.zpowers t) :=
    Subgroup.card_map_of_injective hι₂
  have hnorm : A₂ ≤ Subgroup.normalizer (A₁ : Set J) := by
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    rintro _ ⟨b, -, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨a, -, rfl⟩
    exact hcomm a b
  have hinf : A₁ ⊓ A₂ = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨⟨a, -, rfl⟩, ⟨b, -, hb⟩⟩
    exact Subgroup.mem_bot.2 (hdisj a b hb.symm)
  have hsup : Nat.card (A₁ ⊔ A₂ : Subgroup J) = Nat.card (Subgroup.zpowers t) ^ 2 := by
    rw [inv_card_sup hnorm hinf, hc1, hc2, sq]
  set x₁ : J := ι₁ t
  set x₂ : J := ι₂ t
  have hle : A₁ ⊔ A₂ ≤ Subgroup.closure ({x₁, x₂} : Set J) := by
    refine sup_le ?_ ?_
    · rw [hA₁, MonoidHom.map_zpowers, Subgroup.zpowers_le]
      exact Subgroup.subset_closure (Set.mem_insert _ _)
    · rw [hA₂, MonoidHom.map_zpowers, Subgroup.zpowers_le]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hdvd := Subgroup.card_dvd_of_le hle
  have hfac := (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').2 hdvd p
  rw [hsup, Nat.factorization_pow, smul_apply, smul_eq_mul] at hfac
  exact ker_eq_bot_of_swap hp2 π hπ hC hCp x₁ x₂ w (hcomm t t) (hw₁ t) (hw₂ t)
    (hord.trans hfac)

end CFSG.ClassicalInvolution.Asc77.SCH
