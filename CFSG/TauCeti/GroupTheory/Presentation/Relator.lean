module

public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.List.Lemmas
public import Init.SimpLemmas
public import TauCeti.GroupTheory.Presentation.Relator

/-!
# Supplementary lemmas for `TauCeti.GroupTheory.Presentation.Relator`

Lemmas about notions from `TauCeti.GroupTheory.Presentation.Relator` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

/-- Transporting a relator expression along an equality of generator counts transports its compiled
word letterwise. -/
theorem toWord_cast {n m : ℕ} (h : n = m) (r : TauCeti.Relator (Fin n)) :
    (cast (congrArg (fun k => TauCeti.Relator (Fin k)) h) r : TauCeti.Relator (Fin m)).toWord =
      r.toWord.map (Prod.map (Fin.cast h) id) := by
  cases h
  simp

end CFSG
