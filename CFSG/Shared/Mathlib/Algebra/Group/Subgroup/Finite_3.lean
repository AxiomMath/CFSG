module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Torsor.Defs

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_zpowers_of_conj_mem [Finite G] {z g : G}
    (h : g * z * g⁻¹ ∈ zpowers z) : g ∈ normalizer ((zpowers z : Subgroup G) : Set G) := by
  have hle : (zpowers z).map (MulAut.conj g).toMonoidHom ≤ zpowers z := by
    rw [MonoidHom.map_zpowers, zpowers_le]
    exact h
  exact mem_normalizer_iff_map_conj_eq.mpr
    (Subgroup.eq_of_le_of_card_ge hle (card_map_of_injective (MulAut.conj g).injective).ge)

end CFSG

namespace CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem card_subgroup_pos [Finite G] (H : Subgroup G) : 0 < Nat.card H := Nat.card_pos

end CFSG.Quasithin
