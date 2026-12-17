module
public import Init.Core
public import Init.Data.Array.Lemmas
public import Init.Data.Array.Set


/-!
# Supplementary lemmas for `Init.Data.Array.Set`

Lemmas about notions from `Init.Data.Array.Set` that are used in several places across the library,
stated and proved without Mathlib.
-/

public section

namespace CFSG

theorem foldl_set_size (f : Nat → Nat) :
    ∀ (L : List Nat) (t : Array Nat), (L.foldl (fun t i => t.set! (f i) i) t).size = t.size
  | [], _ => rfl
  | x :: L, t => by rw [List.foldl_cons, foldl_set_size f L, Array.size_set!]

theorem size_foldl_set (ps : List (Nat × Nat)) :
    ∀ v : Array Nat, (ps.foldl (fun v q => v.set! q.1 q.2) v).size = v.size := by
  induction ps with
  | nil => intro v; rfl
  | cons q ps ih => intro v; rw [List.foldl_cons, ih]; simp

theorem size_set!' (M : Array Nat) (i x : Nat) : (M.set! i x).size = M.size := by
  simp [Array.set!]

section

theorem size_setG {α : Type} {a : Array α} {i : Nat} {v : α} : (a.set! i v).size = a.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

end

end CFSG

end

namespace CFSG.KS.SporSch

public theorem set_getG {α : Type} [Inhabited α] {a : Array α} {i j : Nat} {v : α}
    (hi : i < a.size) : (a.set! i v)[j]! = if j = i then v else a[j]! := by
  by_cases hj : j < a.size
  · have hj' : j < (a.set! i v).size := by rw [size_setG]; exact hj
    rw [getElem!_pos _ j hj', getElem!_pos a j hj]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds]
    by_cases hij : j = i
    · subst hij
      simp
    · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]
  · have hj' : ¬ j < (a.set! i v).size := by rw [size_setG]; exact hj
    have hij : j ≠ i := by omega
    rw [getElem!_neg _ j hj', getElem!_neg a j hj, ite_eq_right hij]

end CFSG.KS.SporSch
