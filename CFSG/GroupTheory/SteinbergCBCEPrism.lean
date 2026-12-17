module

public import Mathlib

public section

namespace CFSG.GroupTheory.CartanEilenberg

open Finset

section Prism

variable {X : Type*}

local macro "prism_close" : tactic =>
  `(tactic| first
    | (exfalso; omega)
    | (congr 1 <;> ext <;> simp only [Fin.val_mk, val_succAbove, Fin.val_succ, Fin.val_castSucc,
        Fin.val_last, Fin.val_zero] <;> split_ifs <;> omega)
    | (congr 2 <;> ext <;> simp only [Fin.val_mk, val_succAbove, Fin.val_succ, Fin.val_castSucc,
        Fin.val_last, Fin.val_zero] <;> split_ifs <;> omega))

end Prism

end CFSG.GroupTheory.CartanEilenberg
