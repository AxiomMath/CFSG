module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

namespace CFSG.Monster.GMS
variable {G : Type*} [Group G]

public theorem card_centralizer_inf_conj (g x y : G) :
    Nat.card ↥(Subgroup.centralizer ({g * x * g⁻¹} : Set G) ⊓
        Subgroup.centralizer ({g * y * g⁻¹} : Set G)) =
      Nat.card ↥(Subgroup.centralizer ({x} : Set G) ⊓ Subgroup.centralizer ({y} : Set G)) :=
  card_cent_inf_mulEquiv (MulAut.conj g) x y

end CFSG.Monster.GMS
