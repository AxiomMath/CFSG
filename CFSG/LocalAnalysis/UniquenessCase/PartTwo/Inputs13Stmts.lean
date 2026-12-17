module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs16a

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup
open scoped commutatorElement

section Vocabulary

@[expose] def IsZ3TimesPOnePlusTwo (X : Type) [Group X] : Prop :=
  ∃ (H : Type) (_ : Group H), IsPOnePlusTwo 3 H ∧ Nonempty (X ≃* Multiplicative (ZMod 3) × H)

@[expose] def IsZ3WrZ3 (X : Type) [Group X] : Prop :=
  Nat.card X = 81 ∧ ∃ (z : Fin 3 → X) (b : X), (∀ i, z i ^ 3 = 1) ∧
    (∀ i j, Commute (z i) (z j)) ∧ b ^ 3 = 1 ∧ (∀ i, b * z i * b⁻¹ = z (i + 1)) ∧
    Subgroup.closure (Set.range z ∪ {b}) = ⊤

end Vocabulary

@[expose] def W4Lem13_1 : Prop :=
  ∀ (W : Type) [CommGroup W] [Finite W], (∀ w : W, w ^ 2 = 1) →
    ∀ t : MulAut W, orderOf t = 2 → rk ↥(commSub ⊤ (Subgroup.zpowers t)) ≤ 3 →
      ∀ (p : ℕ) (P : Subgroup (MulAut W)), p.Prime → IsPGroup p ↥P → P ≠ ⊥ →
        (∀ x ∈ P, t * x * t⁻¹ ∈ P) → ⁅P, Subgroup.zpowers t⁆ = P →
          p ≤ 7 ∧ ((3 < p ∨ InducesTransvection t ⊤) → Nat.card P = p)

@[expose] def W4Lem13_2Min : Prop :=
  ∀ (W : Type) [CommGroup W] [Finite W], (∀ w : W, w ^ 2 = 1) →
    ∀ t : MulAut W, orderOf t = 2 → rk ↥(commSub ⊤ (Subgroup.zpowers t)) ≤ 3 →
      ∀ (p : ℕ) (P : Subgroup (MulAut W)), p.Prime → IsPGroup p ↥P → P ≠ ⊥ →
        (∀ x ∈ P, t * x * t⁻¹ ∈ P) → ⁅P, Subgroup.zpowers t⁆ = P →
          (∀ U : Subgroup W, StableUnder (P ⊔ Subgroup.zpowers t) U →
            (∀ y ∈ P ⊔ Subgroup.zpowers t, (∀ u ∈ U, y u = u) → y = 1) → U = ⊤) →
          (IsCyclic ↥P ∧ Nat.card P ≤ 9) ∨
          (∃ n : ℕ, n ≤ 3 ∧ IsElemAbelianOfRank 3 n ↥P) ∨
          (IsPOnePlusTwo 3 ↥P ∧ rk ↥(commSub ⊤ P) = 6) ∨
          ((IsZ3TimesPOnePlusTwo ↥P ∨ IsZ3WrZ3 ↥P) ∧
            rk ↥(commSub ⊤ (Subgroup.zpowers t)) = 3 ∧
            ∃! Q : Subgroup (MulAut W), Q ≤ P ∧ IsPOnePlusTwo 3 ↥Q ∧ rk ↥(commSub ⊤ Q) = 6)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

end

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement

public theorem w16g_isZ3WrZ3_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : IsZ3WrZ3 X) : IsZ3WrZ3 Y := by
  obtain ⟨hcard, z, b, hz, hcomm, hb, hconj, hgen⟩ := h
  refine ⟨?_, fun i => e (z i), e b, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.card_congr e.toEquiv, hcard]
  · intro i; rw [← map_pow, hz i, map_one]
  · intro i j; exact (hcomm i j).map e
  · rw [← map_pow, hb, map_one]
  · intro i
    rw [← map_inv, ← map_mul, ← map_mul, hconj i]
  · have himg : Set.range (fun i => e (z i)) ∪ {e b} =
        (e : X →* Y) '' (Set.range z ∪ {b}) := by
      ext y
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, Set.mem_image]
      constructor
      · rintro (⟨i, rfl⟩ | rfl)
        · exact ⟨z i, Or.inl ⟨i, rfl⟩, rfl⟩
        · exact ⟨b, Or.inr rfl, rfl⟩
      · rintro ⟨x, hx | rfl, rfl⟩
        · obtain ⟨i, rfl⟩ := hx; exact Or.inl ⟨i, rfl⟩
        · exact Or.inr rfl
    have hmap := MonoidHom.map_closure (e : X →* Y) (Set.range z ∪ {b})
    rw [hgen, Subgroup.map_top_of_surjective _ e.surjective] at hmap
    rw [← himg] at hmap
    exact hmap.symm

end CFSG.LocalAnalysis.WeakClosure81
