module

public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Combinatorics.Quiver.Schreier

/-!
# Supplementary lemmas for `Mathlib.Combinatorics.Quiver.Schreier`

Lemmas about notions from `Mathlib.Combinatorics.Quiver.Schreier` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem map_evalWord {G H : Type*} [Group G] [Group H] (φ : G →* H) {S : Type*} (ι : S → G)
    (w : List (S × Bool)) :
    φ (Quiver.SchreierGraph.evalWord ι w) = Quiver.SchreierGraph.evalWord (φ ∘ ι) w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨s, b⟩ := a
    cases b
    · simp [ih]
    · simp [ih]

end CFSG
