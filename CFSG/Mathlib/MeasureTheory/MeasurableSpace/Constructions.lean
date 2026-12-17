module

public import Init.Core
public import Init.Data.Zero
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.ZMod.Defs

/-!
# Supplementary lemmas for `Mathlib.MeasureTheory.MeasurableSpace.Constructions`

Lemmas about notions from `Mathlib.MeasureTheory.MeasurableSpace.Constructions` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem coord_ne_one_of_axis {G : Type} [Group G] {p n : ℕ} {Bs : Subgroup G}
    (eta : ↥Bs ≃* (Fin n → Multiplicative (ZMod p))) (b : ↥Bs) (hb : b ≠ 1)
    (i : Fin n) (hoff : ∀ k, k ≠ i → eta b k = 1) : eta b i ≠ 1 := by
  intro hi
  apply hb
  apply (MulEquiv.map_eq_one_iff eta).mp
  funext k
  by_cases hki : k = i
  · subst k
    exact hi
  · exact hoff k hki

theorem eta_ne_one_of_ne_one {p n : ℕ} {G : Type} [Group G] {Bs : Subgroup G}
    {x : G} (hx : x ∈ Bs) {eta : ↥Bs ≃* (Fin n → Multiplicative (ZMod p))}
    (hx1 : x ≠ 1) : eta ⟨x, hx⟩ ≠ 1 := by
  intro h
  apply hx1
  have h' : (⟨x, hx⟩ : ↥Bs) = 1 := eta.injective (by simpa using h)
  simpa using congrArg Subtype.val h'

end CFSG
