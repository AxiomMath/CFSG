module

public import CFSG.Foundations.Basic

public section

namespace CFSG

open Subgroup

variable (S : Type*) [Group S]

@[expose] def higherElemThompsonFamily (j : ℕ) : Set (Subgroup S) :=
  {A | IsElementaryAbelian 2 A ∧ pRank 2 A = pRank 2 S - j}

@[expose] def higherElemThompson (j : ℕ) : Subgroup S :=
  sSup (higherElemThompsonFamily S j)

variable {S}

@[expose] def omegaOneCenter (J : Subgroup S) : Subgroup S where
  carrier := {z | z ∈ (center J).map J.subtype ∧ z ^ 2 = 1}
  one_mem' := ⟨one_mem _, one_pow 2⟩
  mul_mem' := by
    rintro _ _ ⟨⟨a, ha, rfl⟩, hap⟩ ⟨⟨b, hb, rfl⟩, hbp⟩
    refine ⟨mul_mem (mem_map_of_mem _ ha) (mem_map_of_mem _ hb), ?_⟩
    have hab : Commute (a : S) b :=
      (show Commute b a from mem_center_iff.mp ha b).symm.map J.subtype
    change (a : S) ^ 2 = 1 at hap
    change (b : S) ^ 2 = 1 at hbp
    change ((a : S) * b) ^ 2 = 1
    rw [hab.mul_pow, hap, hbp, one_mul]
  inv_mem' := by
    rintro _ ⟨hz, hzp⟩
    exact ⟨inv_mem hz, by rw [inv_pow, hzp, inv_one]⟩

variable (S) in
@[expose] def higherElemThompsonOmega (j : ℕ) : Subgroup S :=
  omegaOneCenter (higherElemThompson S j)

theorem omegaOneCenter_bot : omegaOneCenter (⊥ : Subgroup S) = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨⟨a, -, rfl⟩, -⟩
  rw [mem_bot]
  exact mem_bot.mp a.2

theorem pRank_eq_of_card_eq_pow {A : Type*} [Group A] [Finite A] {p k : ℕ} (hp : 1 < p)
    [IsElementaryAbelian p A] (hk : Nat.card A = p ^ k) : pRank p A = k := by
  have htop : IsElementaryAbelian p (⊤ : Subgroup A) :=
    { toIsMulCommutative := ⟨⟨fun a b => Subtype.ext (mul_comm' (a : A) b)⟩⟩
      exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun x => Subtype.ext (by
        rw [Subgroup.coe_pow, Subgroup.coe_one]
        exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
          (IsElementaryAbelian.exponent_dvd_p p A) (x : A)) }
  have hbound : ∀ r ∈ {r : ℕ | ∃ B : Subgroup A, IsElementaryAbelian p B ∧ Nat.card B = p ^ r},
      r ≤ k := by
    rintro r ⟨B, -, hB⟩
    have h := Subgroup.card_le_card_group B
    rw [hB, hk] at h
    exact (Nat.pow_le_pow_iff_right hp).mp h
  have hmem : k ∈ {r : ℕ | ∃ B : Subgroup A, IsElementaryAbelian p B ∧ Nat.card B = p ^ r} :=
    ⟨⊤, htop, by rw [Subgroup.card_top, hk]⟩
  exact le_antisymm (csSup_le ⟨k, hmem⟩ hbound) (le_csSup ⟨k, hbound⟩ hmem)

theorem mem_higherElemThompsonFamily_iff [Finite S] (j : ℕ) (A : Subgroup S) :
    A ∈ higherElemThompsonFamily S j ↔
      IsElementaryAbelian 2 A ∧ Nat.card A = 2 ^ (pRank 2 S - j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨hA, hrank⟩
    obtain ⟨k, hk⟩ := (IsElementaryAbelian.isPGroup 2 A).exists_card_eq
    refine ⟨hA, ?_⟩
    rw [hk, ← hrank, pRank_eq_of_card_eq_pow one_lt_two hk]
  · rintro ⟨hA, hcard⟩
    exact ⟨hA, pRank_eq_of_card_eq_pow one_lt_two hcard⟩

variable (S)

theorem higherElemThompson_zero [Finite S] : higherElemThompson S 0 = elemThompson S 2 := by
  unfold higherElemThompson elemThompson
  congr 1
  ext A
  rw [mem_higherElemThompsonFamily_iff, Nat.sub_zero]
  rfl

theorem higherElemThompsonFamily_pRank [Finite S] :
    higherElemThompsonFamily S (pRank 2 S) = {⊥} := by
  ext A
  rw [mem_higherElemThompsonFamily_iff, Nat.sub_self, pow_zero, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    exact Subgroup.card_eq_one.mp h
  · rintro rfl
    refine ⟨{ toIsMulCommutative := ⟨⟨fun a b => Subtype.ext (by
                rw [Subgroup.coe_mul, Subgroup.coe_mul, mem_bot.mp a.2, mem_bot.mp b.2])⟩⟩
              exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun x =>
                Subtype.ext (by rw [Subgroup.coe_pow, mem_bot.mp x.2, one_pow,
                  Subgroup.coe_one]) }, Subgroup.card_bot⟩

theorem higherElemThompson_pRank [Finite S] : higherElemThompson S (pRank 2 S) = ⊥ := by
  rw [higherElemThompson, higherElemThompsonFamily_pRank, sSup_singleton]

theorem higherElemThompsonOmega_pRank [Finite S] :
    higherElemThompsonOmega S (pRank 2 S) = ⊥ := by
  rw [higherElemThompsonOmega, higherElemThompson_pRank, omegaOneCenter_bot]

end CFSG

end

namespace CFSG.RankThree.PartTwo.Sec18.Item181ThreeProof
open CFSG
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_omegaOneCenter_top_iff {S : Type*} [Group S] (z : S) :
    z ∈ CFSG.omegaOneCenter (⊤ : Subgroup S) ↔ z ∈ Subgroup.center S ∧ z ^ 2 = 1 := by
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    refine ⟨Subgroup.mem_center_iff.mpr fun y => ?_, hz⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hw ⟨y, Subgroup.mem_top y⟩)
  · rintro ⟨hz, hz2⟩
    refine ⟨⟨⟨z, Subgroup.mem_top z⟩, Subgroup.mem_center_iff.mpr fun y => Subtype.ext ?_, rfl⟩,
      hz2⟩
    exact Subgroup.mem_center_iff.mp hz y

end CFSG.RankThree.PartTwo.Sec18.Item181ThreeProof

namespace CFSG.Quasithin.SteinbergBK
open Subgroup
open CFSG
variable {S : Type*} [Group S] [Finite S]

public theorem higherElemThompson_characteristic (j : ℕ) : (higherElemThompson S j).Characteristic := by
  rw [characteristic_iff_map_le]
  intro ϕ
  rw [map_le_iff_le_comap]
  refine sSup_le fun A hA => ?_
  rw [← map_le_iff_le_comap]
  refine le_sSup ?_
  rw [mem_higherElemThompsonFamily_iff] at hA ⊢
  obtain ⟨hAe, hAc⟩ := hA
  have := hAe
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨IsElementaryAbelian.map ϕ.toMonoidHom, by rw [card_map_of_injective ϕ.injective, hAc]⟩

end CFSG.Quasithin.SteinbergBK

namespace CFSG.GH74.GLS.C3.Layer1.Back
open Subgroup
open CFSG
variable {G : Type} [Group G]

public theorem card_eq_two_pow_pRank [Finite G] {U : Subgroup G} (h : CFSG.IsElementaryAbelian 2 ↥U) :
    Nat.card ↥U = 2 ^ pRank 2 ↥U := by
  have hp : IsPGroup 2 ↥U := CFSG.IsElementaryAbelian.isPGroup 2 ↥U
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hp
  rw [hk, CFSG.pRank_eq_of_card_eq_pow one_lt_two hk]

end CFSG.GH74.GLS.C3.Layer1.Back

namespace CFSG.RankThree.PartTwo.Sec18.Item181ThreeProof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open Subgroup
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem omegaOneCenter_top_characteristic {S : Type*} [Group S] :
    (CFSG.omegaOneCenter (⊤ : Subgroup S)).Characteristic := by
  rw [Subgroup.characteristic_iff_map_le]
  rintro φ _ ⟨z, hz, rfl⟩
  rw [SetLike.mem_coe, mem_omegaOneCenter_top_iff] at hz
  rw [mem_omegaOneCenter_top_iff]
  refine ⟨Subgroup.mem_center_iff.mpr fun y => ?_, by
    change φ z ^ 2 = 1
    rw [← map_pow, hz.2, map_one]⟩
  obtain ⟨y, rfl⟩ := φ.surjective y
  change φ y * φ z = φ z * φ y
  rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz.1 y]

end CFSG.RankThree.PartTwo.Sec18.Item181ThreeProof

namespace CFSG.Quasithin.SteinbergBK
open Subgroup
open CFSG
variable {S : Type*} [Group S]

public theorem mem_omegaOneCenter_iff (J : Subgroup S) (z : S) :
    z ∈ omegaOneCenter J ↔ z ∈ J ∧ (∀ y ∈ J, y * z = z * y) ∧ z ^ 2 = 1 := by
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    exact ⟨w.2, fun y hy => congrArg Subtype.val (mem_center_iff.mp hw ⟨y, hy⟩), hz⟩
  · rintro ⟨hzJ, hc, hz⟩
    exact ⟨⟨⟨z, hzJ⟩, mem_center_iff.mpr fun y => Subtype.ext (hc y y.2), rfl⟩, hz⟩

end CFSG.Quasithin.SteinbergBK

namespace CFSG.Quasithin.H13.QRC
open Subgroup
open CFSG
open scoped commutatorElement
variable {H : Type*} [Group H]

public theorem mem_omegaOneCenter_iff {J : Subgroup H} {z : H} :
    z ∈ omegaOneCenter J ↔ z ∈ J ∧ (∀ w ∈ J, w * z = z * w) ∧ z ^ 2 = 1 := by
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hz⟩
    exact ⟨y.2, fun w hw => congrArg Subtype.val (mem_center_iff.1 hy ⟨w, hw⟩), hz⟩
  · rintro ⟨hz, hc, hz2⟩
    exact ⟨⟨⟨z, hz⟩, mem_center_iff.2 fun w => Subtype.ext (hc w w.2), rfl⟩, hz2⟩

end CFSG.Quasithin.H13.QRC
