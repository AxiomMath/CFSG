module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace CFSG.EvenSmallLie.UnitarySix.Hunt
open Subgroup

public theorem card_eq_card_ker_mul_card_map {A B : Type*} [Group A] [Group B] [Finite A] (ρ : A →* B)
    {K : Subgroup A} (hK : ρ.ker ≤ K) : Nat.card K = Nat.card ρ.ker * Nat.card (K.map ρ) := by
  set ψ := ρ.comp K.subtype
  have hker : Nat.card ψ.ker = Nat.card ρ.ker := by
    have h : ψ.ker.map K.subtype = ρ.ker := by
      rw [← MonoidHom.comap_ker, map_comap_eq, range_subtype, inf_eq_right.2 hK]
    rw [← h, card_map_of_injective K.subtype_injective]
  rw [card_eq_card_quotient_mul_card_subgroup ψ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv, hker, mul_comm,
    MonoidHom.range_comp, range_subtype]

end CFSG.EvenSmallLie.UnitarySix.Hunt

namespace CFSG

public theorem card_eq_range_mul_ker {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]

end CFSG

namespace CFSG.HardMathSupport.Dickson.I271.TabFi23O7

public theorem _root_.CFSG.HardMathSupport.Dickson.I271.card_range_mul_card_ker_aux {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Nat.card f.range * Nat.card f.ker = Nat.card G := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]

end CFSG.HardMathSupport.Dickson.I271.TabFi23O7

namespace CFSG.LargeEvenClassification.Helpers
universe groupUniverse targetUniverse

public theorem card_comap_of_surjective {Source : Type groupUniverse} [Group Source]
    {Target : Type targetUniverse} [Group Target] (quotient : Source →* Target)
    (hsurjective : Function.Surjective quotient) (Image : Subgroup Target) :
    Nat.card (Image.comap quotient) = Nat.card Image * Nat.card quotient.ker := by
  let restriction := quotient.subgroupComap Image
  have hrestriction : Function.Surjective restriction :=
    quotient.subgroupComap_surjective Image hsurjective
  have hkernel : restriction.ker = quotient.ker.subgroupOf (Image.comap quotient) := by
    ext element
    change restriction element = 1 ↔ quotient element = 1
    exact Subtype.ext_iff
  have hkerLe : quotient.ker ≤ Image.comap quotient := by
    intro element helement
    change quotient element ∈ Image
    rw [MonoidHom.mem_ker.mp helement]
    exact Image.one_mem
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup restriction.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective restriction hrestriction).toEquiv,
    hkernel, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hkerLe).toEquiv]

end CFSG.LargeEvenClassification.Helpers
