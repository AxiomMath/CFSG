module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Init.Data.Zero
public import Init.SimpLemmas

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Pi.Lemmas`

Lemmas about notions from `Mathlib.Algebra.Group.Pi.Lemmas` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem commute_mulSingle_of_ne {ι : Type} [DecidableEq ι] {M : ι → Type} [∀ i, Group (M i)]
    {i j : ι} (hij : i ≠ j) (u : M i) (v : M j) :
    Commute (MonoidHom.mulSingle M i u) (MonoidHom.mulSingle M j v) := by
  show MonoidHom.mulSingle M i u * MonoidHom.mulSingle M j v =
    MonoidHom.mulSingle M j v * MonoidHom.mulSingle M i u
  ext k
  by_cases hki : k = i
  · subst hki
    simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj
      simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hki]
    · simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hki, Pi.mulSingle_eq_of_ne hkj]

section

theorem uni_mulSingle_conj {r : ℕ} {H : Fin r → Type} [∀ i, Group (H i)] (i : Fin r) (g : ∀ j, H j)
    (w : H i) :
    g * MonoidHom.mulSingle H i w * g⁻¹ = MonoidHom.mulSingle H i (g i * w * (g i)⁻¹) := by
  ext j
  by_cases h : j = i
  · subst h
    simp [MonoidHom.mulSingle_apply]
  · simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h]

end

end CFSG
