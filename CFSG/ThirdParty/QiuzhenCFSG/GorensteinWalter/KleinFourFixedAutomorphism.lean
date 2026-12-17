module

public import Mathlib.GroupTheory.SpecificGroups.KleinFour

namespace CFSG
end CFSG
open CFSG

/-!
# Automorphisms of a Klein four-group fixing a nonidentity element

This module isolates the elementary automorphism calculation used in the
Klein-four normalizer analysis for Gorenstein--Walter Part I, Lemma 2.2.
-/

namespace CFSG.GorensteinWalter

end CFSG.GorensteinWalter

namespace CFSG.OddTranspositions.PartFour

public theorem not_isMulCommutative_of_not_prime {S : Type} [Group S] [IsSimpleGroup S]
    (h : ¬ (Nat.card S).Prime) : ¬ IsMulCommutative S := fun hc => by
  have := hc
  exact h ((Group.is_simple_iff_prime_card (α := S)).mp inferInstance)

end CFSG.OddTranspositions.PartFour

namespace CFSG.Walter.Bender44
variable {G : Type} [Group G] [Finite G]

end CFSG.Walter.Bender44

namespace CFSG

public theorem nonab_of_simple_card {K : Type} [Group K] [Finite K] [IsSimpleGroup K]
    (hp : ¬ (Nat.card K).Prime) : ∃ a b : K, a * b ≠ b * a := by
  by_contra h
  push Not at h
  let _ : CommGroup K := { ‹Group K› with mul_comm := h }
  exact hp IsSimpleGroup.prime_card

end CFSG

namespace CFSG.ComponentClassification.CatFactsL4U4.L2Unb

public theorem isKleinFour_of_equiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) [hY : IsKleinFour Y] :
    IsKleinFour X :=
  ⟨by rw [Nat.card_congr e.toEquiv]; exact hY.card_four,
    by rw [Monoid.exponent_eq_of_mulEquiv e]; exact hY.exponent_two⟩

end CFSG.ComponentClassification.CatFactsL4U4.L2Unb

namespace CFSG.Quasithin.E2.E22N.E111L

public theorem isKleinFour_of_equiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (h : IsKleinFour Y) :
    IsKleinFour X :=
  ⟨by rw [Nat.card_congr e.toEquiv]; exact h.card_four,
    by rw [Monoid.exponent_eq_of_mulEquiv e]; exact h.exponent_two⟩

end CFSG.Quasithin.E2.E22N.E111L

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L208g2
variable {Y : Type} [Group Y]

public theorem odd_orderOf_mul_of_commute {x y : Y} (h : Commute x y) (hx : Odd (orderOf x))
    (hy : Odd (orderOf y)) : Odd (orderOf (x * y)) :=
  (hx.mul hy).of_dvd_nat ((h.orderOf_mul_dvd_lcm).trans (Nat.lcm_dvd_mul _ _))

end CFSG.GH74.GLS.Stage2.Final.Thm6.L208g2

namespace CFSG.ABGDGroups

public theorem isKleinFour_map_of_injective {G G' : Type*} [Group G] [Group G'] {f : G →* G'}
    (hf : Function.Injective f) {V : Subgroup G} (hV : IsKleinFour V) : IsKleinFour (V.map f) :=
  ⟨by rw [← Nat.card_congr (V.equivMapOfInjective f hf).toEquiv]; exact hV.card_four,
    by rw [← Monoid.exponent_eq_of_mulEquiv (V.equivMapOfInjective f hf)]; exact hV.exponent_two⟩

end CFSG.ABGDGroups
