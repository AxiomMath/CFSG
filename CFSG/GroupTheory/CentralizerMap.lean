module

public import Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG

variable {G H : Type*} [Group G] [Group H]

theorem centralizer_inter_map (e : G ≃* H) (N : Subgroup G) (t : G) :
    (N ⊓ Subgroup.centralizer ({t} : Set G)).map e.toMonoidHom =
      N.map e.toMonoidHom ⊓ Subgroup.centralizer ({e t} : Set H) := by
  rw [Subgroup.map_inf _ _ _ e.injective, map_centralizer_singleton_eq]

end CFSG
