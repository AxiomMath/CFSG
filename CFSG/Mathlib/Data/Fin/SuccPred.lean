module

public import Init.Core
public import Init.Data.Fin.Basic
public import Init.Data.Fin.Lemmas
public import Init.Data.Nat.Basic
public import Mathlib.Data.Fin.SuccPred

/-!
# Supplementary lemmas for `Mathlib.Data.Fin.SuccPred`

Lemmas about notions from `Mathlib.Data.Fin.SuccPred` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem castPred5_0 (h : (0 : Fin 5) ≠ Fin.last 4) :
    Fin.castPred (0 : Fin 5) h = (0 : Fin 4) := by rw [Fin.castPred_mk]; rfl

theorem castPred5_1 (h : (1 : Fin 5) ≠ Fin.last 4) :
    Fin.castPred (1 : Fin 5) h = (1 : Fin 4) := by rw [Fin.castPred_mk]; rfl

theorem castPred5_2 (h : (2 : Fin 5) ≠ Fin.last 4) :
    Fin.castPred (2 : Fin 5) h = (2 : Fin 4) := by rw [Fin.castPred_mk]; rfl

theorem castPred5_3 (h : (3 : Fin 5) ≠ Fin.last 4) :
    Fin.castPred (3 : Fin 5) h = (3 : Fin 4) := by rw [Fin.castPred_mk]; rfl

theorem castPred6_0 (h : (0 : Fin 6) ≠ Fin.last 5) :
    Fin.castPred (0 : Fin 6) h = (0 : Fin 5) := by rw [Fin.castPred_mk]; rfl

theorem castPred6_1 (h : (1 : Fin 6) ≠ Fin.last 5) :
    Fin.castPred (1 : Fin 6) h = (1 : Fin 5) := by rw [Fin.castPred_mk]; rfl

theorem castPred6_2 (h : (2 : Fin 6) ≠ Fin.last 5) :
    Fin.castPred (2 : Fin 6) h = (2 : Fin 5) := by rw [Fin.castPred_mk]; rfl

theorem castPred6_3 (h : (3 : Fin 6) ≠ Fin.last 5) :
    Fin.castPred (3 : Fin 6) h = (3 : Fin 5) := by rw [Fin.castPred_mk]; rfl

theorem castPred6_4 (h : (4 : Fin 6) ≠ Fin.last 5) :
    Fin.castPred (4 : Fin 6) h = (4 : Fin 5) := by rw [Fin.castPred_mk]; rfl

end CFSG
