module

public import Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.ComponentClassification.AschbacherToolkit

@[expose] def GlaubermanSylowFixedSolvable : Prop :=
  ∀ (X : Type) [Group X] [Finite X], IsSimpleGroup X → Even (Nat.card X) →
    ∀ (S : Sylow 2 X) (A : Subgroup (MulAut X)),
      (∀ α ∈ A, ∀ s ∈ (S : Subgroup X), α s = s) → Group.IsSolvable A

@[expose] def GlaubermanSimplePerfect : Prop :=
  ∀ (X : Type) [Group X] [Finite X], IsSimpleGroup X → Even (Nat.card X) →
    ∀ (S : Sylow 2 X) (K : Subgroup (MulAut X)), Group.IsPerfect K →
      (∀ α ∈ K, ∀ s ∈ (S : Subgroup X), α s = s) → K = ⊥

theorem glaubermanSimplePerfect_of_sylowFixedSolvable (h : GlaubermanSylowFixedSolvable) :
    GlaubermanSimplePerfect := by
  intro X _ _ hX heven S K hK hfix
  have hsolv := h X hX heven S K hfix
  by_contra hne
  have : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hne
  exact Group.IsPerfect.not_isSolvable _ hsolv

end CFSG.ComponentClassification.AschbacherToolkit

end

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.G2Aux

public theorem le_commutator_of_isPerfect {G : Type*} [Group G] {N C : Subgroup G}
    (hN : Group.IsPerfect N) (hNC : N ≤ C) : N ≤ ⁅C, C⁆ := by
  have h := congrArg (Subgroup.map N.subtype) hN.commutator_eq_top
  rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at h
  exact fun x hx => Subgroup.commutator_mono hNC hNC (by rw [h]; exact hx)

end CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.G2Aux
