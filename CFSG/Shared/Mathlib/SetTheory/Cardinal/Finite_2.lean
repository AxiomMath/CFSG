module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Tactic.Group

namespace CFSG

open scoped Pointwise commutatorElement in
public theorem lemma101_natCard_sup_eq_mul
    {G : Type*} [Group G] (A B : Subgroup G)
    (hnormal : B ≤ Subgroup.normalizer (A : Set G))
    (hdisjoint : Disjoint A B) :
    Nat.card (A ⊔ B : Subgroup G) = Nat.card A * Nat.card B := by
  let toSup : A × B → ↥(A ⊔ B) := fun z =>
    ⟨(z.1 : G) * (z.2 : G),
      Subgroup.mul_mem_sup z.1.property z.2.property⟩
  have hinj : Function.Injective toSup := by
    intro x y hxy
    apply Subgroup.mul_injective_of_disjoint hdisjoint
    exact congrArg Subtype.val hxy
  have hsurj : Function.Surjective toSup := by
    intro z
    have hz : (z : G) ∈ (A : Set G) * (B : Set G) := by
      rw [← Subgroup.coe_mul_of_right_le_normalizer_left A B hnormal]
      exact z.property
    rcases hz with ⟨a, ha, b, hb, hab⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  calc
    Nat.card (A ⊔ B : Subgroup G) = Nat.card (A × B) :=
      Nat.card_congr (Equiv.ofBijective toSup ⟨hinj, hsurj⟩).symm
    _ = Nat.card A * Nat.card B := Nat.card_prod A B

end CFSG

namespace CFSG.OddTranspositions.PartThree.Nine

public theorem card_sup_eq_mul {X : Type*} [Group X] {A B : Subgroup X}
    (hAB : A ≤ Subgroup.normalizer (B : Set X)) (hinf : A ⊓ B = ⊥) :
    Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  have hbij : Function.Bijective (fun p : A × B => (⟨p.1 * p.2, Subgroup.mul_mem _
      (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩ : ↥(A ⊔ B))) := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
      have h : (a : X) * b = a' * b' := congrArg Subtype.val hab
      have h1 : (a' : X)⁻¹ * a = b' * (b : X)⁻¹ := by
        calc (a' : X)⁻¹ * a = (a' : X)⁻¹ * (a * b) * (b : X)⁻¹ := by group
          _ = (a' : X)⁻¹ * (a' * b') * (b : X)⁻¹ := by rw [h]
          _ = b' * (b : X)⁻¹ := by group
      have hmem : (a' : X)⁻¹ * a ∈ A ⊓ B :=
        ⟨A.mul_mem (A.inv_mem a'.2) a.2, by rw [h1]; exact B.mul_mem b'.2 (B.inv_mem b.2)⟩
      rw [hinf, Subgroup.mem_bot] at hmem
      have haa : (a : X) = a' := (inv_mul_eq_one.mp hmem).symm
      have hbb : (b : X) = b' := by
        rw [haa] at h
        exact mul_left_cancel h
      exact Prod.ext (Subtype.ext haa) (Subtype.ext hbb)
    · rintro ⟨x, hx⟩
      rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hAB] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_prod]

end CFSG.OddTranspositions.PartThree.Nine

namespace CFSG.BenderSuzuki
open scoped Pointwise IsMulCommutative

public theorem ii1Hering31_card_sup_eq_mul_of_disjoint_of_commutative
    {Q : Type*} [Group Q] [Finite Q] [IsMulCommutative Q]
    (A B : Subgroup Q) (hdisj : Disjoint A B) :
    Nat.card (A ⊔ B : Subgroup Q) = Nat.card A * Nat.card B := by
  let toSup : A × B → ↑(A ⊔ B) := fun z =>
    ⟨(z.1 : Q) * (z.2 : Q),
      Subgroup.mul_mem_sup z.1.property z.2.property⟩
  have hinj : Function.Injective toSup := by
    intro x y hxy
    apply Subgroup.mul_injective_of_disjoint hdisj
    exact congrArg Subtype.val hxy
  have hsurj : Function.Surjective toSup := by
    intro z
    have hz : (z : Q) ∈ (A : Set Q) * (B : Set Q) := by
      rw [← Subgroup.coe_mul_of_right_le_normalizer_left A B]
      · exact z.property
      · rw [Subgroup.normalizer_eq_top]
        exact le_top
    rcases hz with ⟨a, ha, b, hb, hab⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩
  calc
    Nat.card (A ⊔ B : Subgroup Q) = Nat.card (A × B) :=
      Nat.card_congr (Equiv.ofBijective toSup ⟨hinj, hsurj⟩).symm
    _ = Nat.card A * Nat.card B := Nat.card_prod A B

end CFSG.BenderSuzuki

namespace CFSG.Walter.Suzuki

public theorem card_map_of_inf_ker_eq_bot {G H : Type*} [Group G] [Group H] (f : G →* H)
    (K : Subgroup G) (hK : K ⊓ f.ker = ⊥) : Nat.card (K.map f) = Nat.card K := by
  have hinj : Function.Injective (f.comp K.subtype) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have : (x : G) ∈ K ⊓ f.ker := ⟨x.2, hx⟩
    rw [hK, Subgroup.mem_bot] at this
    exact Subgroup.mem_bot.mpr (Subtype.ext this)
  have hrange : K.map f = (f.comp K.subtype).range := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [hrange]
  exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm

end CFSG.Walter.Suzuki

namespace CFSG.LieType.Multipliers.L34Upper
open Subgroup
open scoped commutatorElement
variable {E : Type*} [Group E] {K : Subgroup E}

public theorem eq_of_card_two (hK : Nat.card K = 2) {y y' : E} (hy : y ∈ K) (hy' : y' ∈ K)
    (h1 : y ≠ 1) (h1' : y' ≠ 1) : y = y' := by
  obtain ⟨a, b, -, hset⟩ := Nat.card_eq_two_iff.mp hK
  have hmem : ∀ z : K, z = a ∨ z = b := fun z => by
    have hz := Set.mem_univ z
    rw [← hset] at hz
    simpa using hz
  have hval : ∀ {z z' : K}, z = z' → (z : E) = z' := fun h => congrArg Subtype.val h
  rcases hmem 1 with h | h <;> rcases hmem ⟨y, hy⟩ with hya | hya <;>
    rcases hmem ⟨y', hy'⟩ with hyb | hyb
  all_goals first
    | exact hval (hya.trans hyb.symm)
    | exact absurd (hval (hya.trans h.symm)) h1
    | exact absurd (hval (hyb.trans h.symm)) h1'

end CFSG.LieType.Multipliers.L34Upper

namespace CFSG
open Subgroup
variable {X : Type*} [Group X]

public theorem card_sup_of_commute {U U' : Subgroup X} (hcomm : U' ≤ centralizer (U : Set X))
    (hdisj : U ⊓ U' = ⊥) : Nat.card (U ⊔ U' : Subgroup X) = Nat.card U * Nat.card U' := by
  have hc : ∀ (m : U) (n : U'), Commute (U.subtype m) (U'.subtype n) := fun m n =>
    (mem_centralizer_iff.mp (hcomm n.2)) m m.2
  have hinj : Function.Injective (U.subtype.noncommCoprod U'.subtype hc) := by
    rw [MonoidHom.noncommCoprod_injective]
    refine ⟨U.subtype_injective, U'.subtype_injective, ?_⟩
    rw [range_subtype, range_subtype, disjoint_iff]
    exact hdisj
  have hrange : (U.subtype.noncommCoprod U'.subtype hc).range = U ⊔ U' := by
    rw [MonoidHom.noncommCoprod_range, range_subtype, range_subtype]
  rw [← hrange, ← Nat.card_prod]
  exact (Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv).symm

end CFSG
