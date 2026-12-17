module

import CFSG.FeitThompson.OddOrderTheorem
import CFSG.GroupTheory.Gorenstein.MaxCardThompson
public import CFSG.GroupTheory.ABGLocalTools.Basic
public import CFSG.LocalAnalysis.ABGTheoremB.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection8.theorem_8_1
import CFSG.Mathlib.Algebra.Pointwise.Stabilizer
import CFSG.Shared.Mathlib.Algebra.Pointwise.Stabilizer

public section

namespace CFSG.ABGTheoremB.V56

open CFSG.ABGLocalTools
open scoped Pointwise

variable {G : Type*} [Group G]

theorem thompsonCenter_map_of_injective {A B : Type*} [Group A] [Group B] [Finite B]
    (f : A →* B) (hf : Function.Injective f) (P : Subgroup A) :
    (CFSG.thompsonCenter P).map f = CFSG.thompsonCenter (P.map f) :=
  CFSG.map_thompsonCenter_of_injective f P (hf.comp P.subtype_injective)

theorem thompsonCenter_map_conj [Finite G] (g : G) (P : Subgroup G) :
    CFSG.thompsonCenter (P.map (MulAut.conj g).toMonoidHom) =
      (CFSG.thompsonCenter P).map (MulAut.conj g).toMonoidHom :=
  (thompsonCenter_map_of_injective _ (MulAut.conj g).injective P).symm

theorem isPGroup_thompsonCenter {p : ℕ} {U : Subgroup G} (hU : IsPGroup p U) :
    IsPGroup p (CFSG.thompsonCenter U) :=
  hU.to_le (CFSG.thompsonCenter_le U)

theorem thompsonCenter_ne_bot [Finite G] {p : ℕ} (hp : p.Prime) {U : Subgroup G}
    (hU : IsPGroup p U) (hne : U ≠ ⊥) : CFSG.thompsonCenter U ≠ ⊥ :=
  have : Fact p.Prime := ⟨hp⟩
  CFSG.section8_centerIn_thompsonSubgroup_ne_bot_of_ne_bot hU hne

theorem isPLocal_normalizer_thompsonCenter [Finite G] {p : ℕ} (hp : p.Prime) {U : Subgroup G}
    (hU : IsPGroup p U) (hne : U ≠ ⊥) :
    IsPLocal p (Subgroup.normalizer (CFSG.thompsonCenter U : Set G)) :=
  ⟨CFSG.thompsonCenter U, thompsonCenter_ne_bot hp hU hne, isPGroup_thompsonCenter hU, rfl⟩

theorem le_normalizer_thompsonCenter_of_odd [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {U W : Subgroup G} (hU : IsPGroup p U) (hWp : ¬ p ∣ Nat.card W) (hWodd : Odd (Nat.card W))
    (hUW : (U : Set G) * (W : Set G) = (W : Set G) * (U : Set G))
    (hcore : pPrimeCoreIn p (U ⊔ W) = ⊥) :
    U ⊔ W ≤ Subgroup.normalizer (CFSG.thompsonCenter U : Set G) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hU
  have hcop : Nat.Coprime (Nat.card U) (Nat.card W) := by
    rw [hk]
    exact Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.2 hWp)
  have hcard : Nat.card (U ⊔ W : Subgroup G) = Nat.card U * Nat.card W :=
    card_sup_eq_mul_of_permutable hUW (Subgroup.disjoint_of_coprime_natCard hcop)
  have hUodd : Odd (Nat.card U) := by
    rw [hk]
    exact (hp.odd_of_ne_two hp2).pow
  set X : Subgroup G := U ⊔ W
  have hXodd : Odd (Nat.card X) := by
    rw [hcard]
    exact hUodd.mul hWodd
  have : Group.IsSolvable X := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hXodd
  have hUX : U ≤ X := le_sup_left
  set U' : Subgroup X := U.subgroupOf X
  have hU'card : Nat.card U' = Nat.card U :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUX).toEquiv
  have hU'p : IsPGroup p U' := hU.comap_subtype
  have hidx : U'.index = Nat.card W := by
    have h := U'.card_mul_index
    rw [hU'card, hcard] at h
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  let S : Sylow p X := hU'p.toSylow (by rw [hidx]; exact hWp)
  have h62 := CFSG.theorem_6_2 hXodd S
  have hcoreX : CFSG.pPrimeCore p X = ⊥ := by
    have h : (CFSG.pPrimeCore p X).map X.subtype = ⊥ := hcore
    exact (Subgroup.map_eq_bot_iff_of_injective _ X.subtype_injective).mp h
  rw [hcoreX, sup_bot_eq] at h62
  have hN : (CFSG.thompsonCenter U').Normal := h62
  have hmap : (CFSG.thompsonCenter U').map X.subtype = CFSG.thompsonCenter U := by
    rw [thompsonCenter_map_of_injective X.subtype X.subtype_injective,
      Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hUX]
  have hle := le_normalizer_map_subtype' X (CFSG.thompsonCenter U')
  rwa [hmap] at hle

end CFSG.ABGTheoremB.V56
