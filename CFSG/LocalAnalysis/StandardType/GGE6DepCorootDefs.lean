module

public import CFSG.LocalAnalysis.StandardType.GGOneFiveDefs

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

section Vocabulary

variable {G : Type} [Group G] [Finite G]

@[expose] def GGReflCentre {Bs : Subgroup G} (φ : MulAut ↥Bs) (c : ↥Bs) : Prop :=
  ∀ b : ↥Bs, φ b * b⁻¹ ∈ Subgroup.zpowers c

@[expose] def GGCorootPt (p : ℕ) {Bs : Subgroup G} (A : Subgroup (MulAut ↥Bs)) (c : ↥Bs) : Prop :=
  c ≠ 1 ∧ ∃ φ ∈ A, GGIsReflection p φ ∧ GGReflCentre φ c

@[expose] def GGCorootOrth (p : ℕ) {Bs : Subgroup G} (A : Subgroup (MulAut ↥Bs)) (a b : ↥Bs) :
    Prop :=
  Subgroup.zpowers a ≠ Subgroup.zpowers b ∧
    ∃ φ ∈ A, ∃ ψ ∈ A, GGIsReflection p φ ∧ GGReflCentre φ a ∧ GGIsReflection p ψ ∧
      GGReflCentre ψ b ∧ φ * ψ = ψ * φ

@[expose] def ggFixedByCentres (p : ℕ) {Bs : Subgroup G} (A : Subgroup (MulAut ↥Bs))
    (S : Set ↥Bs) : Subgroup ↥Bs where
  carrier := {b | ∀ φ ∈ A, GGIsReflection p φ → (∃ c ∈ S, GGReflCentre φ c) → φ b = b}
  one_mem' := fun φ _ _ _ => map_one φ
  mul_mem' := by
    intro a b ha hb φ hφ hr hc
    rw [map_mul, ha φ hφ hr hc, hb φ hφ hr hc]
  inv_mem' := by
    intro a ha φ hφ hr hc
    rw [map_inv, ha φ hφ hr hc]

end Vocabulary

@[expose] def ggTorusAut {L' : Type} [Group L'] [Finite L'] (A : Subgroup (MulAut L')) :
    Subgroup (MulAut ↥A) :=
  ggAutomizer (MulAut.conj : L' →* MulAut L').range A

end CFSG.StandardType

end

namespace CFSG.StandardType

public theorem ggTP_corootPt_of_orth_left {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {Bs : Subgroup G} {A : Subgroup (MulAut ↥Bs)} {a b : ↥Bs} (h : GGCorootOrth p A a b) :
    GGCorootPt p A a := by
  obtain ⟨_, φ, hφA, _, _, hφrefl, hφc, _⟩ := h
  refine ⟨?_, φ, hφA, hφrefl, hφc⟩
  rintro rfl
  have hfix : ∀ x : ↥Bs, φ x = x := by
    intro x
    have hx := hφc x
    rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hx
    exact mul_inv_eq_one.mp hx
  have hcard : Nat.card {x : ↥Bs // φ x = x} = Nat.card ↥Bs :=
    Nat.card_congr (Equiv.subtypeUnivEquiv (fun x : ↥Bs => hfix x))
  have : Nonempty ↥Bs := ⟨1⟩
  have hp1 : p = 1 := by
    apply Nat.mul_left_cancel (Nat.card_pos (α := ↥Bs))
    calc Nat.card ↥Bs * p = Nat.card {x : ↥Bs // φ x = x} * p := by rw [hcard]
      _ = Nat.card ↥Bs := hφrefl.2
      _ = Nat.card ↥Bs * 1 := by rw [mul_one]
  have hp2 : 2 ≤ p := hp.two_le
  omega

end CFSG.StandardType
