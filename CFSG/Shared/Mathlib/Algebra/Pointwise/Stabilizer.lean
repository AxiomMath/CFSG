module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.Complement

namespace CFSG.ABGTheoremB.V56
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem card_sup_eq_mul_of_permutable {U W : Subgroup G}
    (hUW : (U : Set G) * (W : Set G) = (W : Set G) * (U : Set G)) (hdisj : Disjoint U W) :
    Nat.card (U ⊔ W : Subgroup G) = Nat.card U * Nat.card W := by
  have hset := coe_sup_eq_mul_of_mul_comm hUW
  let φ : U × W → (U ⊔ W : Subgroup G) := fun x =>
    ⟨(x.1 : G) * x.2, Subgroup.mul_mem_sup x.1.2 x.2.2⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
      have h1 : (a : G) * b = a' * b' := congrArg Subtype.val hab
      have h2 : (a' : G)⁻¹ * a = b' * (b : G)⁻¹ := by
        calc (a' : G)⁻¹ * a = (a' : G)⁻¹ * (a * b) * (b : G)⁻¹ := by group
          _ = (a' : G)⁻¹ * (a' * b') * (b : G)⁻¹ := by rw [h1]
          _ = b' * (b : G)⁻¹ := by group
      have hU : (a' : G)⁻¹ * a ∈ U := U.mul_mem (U.inv_mem a'.2) a.2
      have hW : (a' : G)⁻¹ * a ∈ W := by
        rw [h2]
        exact W.mul_mem b'.2 (W.inv_mem b.2)
      have h3 : (a' : G)⁻¹ * a = 1 := Subgroup.disjoint_def.mp hdisj hU hW
      have ha : a = a' := Subtype.ext (inv_mul_eq_one.mp h3).symm
      subst ha
      have hb : b = b' := Subtype.ext (mul_left_cancel h1)
      rw [hb]
    · rintro ⟨x, hx⟩
      have hx' : x ∈ (U : Set G) * (W : Set G) := by
        rw [← hset]
        exact hx
      obtain ⟨u, hu, w, hw, rfl⟩ := hx'
      exact ⟨(⟨u, hu⟩, ⟨w, hw⟩), rfl⟩
  rw [← Nat.card_prod]
  exact (Nat.card_eq_of_bijective φ hφ).symm

end CFSG.ABGTheoremB.V56

namespace CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound
open scoped Pointwise

public theorem card_sup_of_permutable {G : Type*} [Group G] [Finite G] {Y R : Subgroup G}
    (hc : (Y : Set G) * (R : Set G) = (R : Set G) * (Y : Set G)) (hd : Y ⊓ R = ⊥) :
    Nat.card ↥(Y ⊔ R) = Nat.card ↥Y * Nat.card ↥R := by
  have hcoe := coe_sup_eq_mul_of_mul_comm hc
  have hY : Y ≤ Y ⊔ R := le_sup_left
  have hR : R ≤ Y ⊔ R := le_sup_right
  have hdisj : Disjoint (Y.subgroupOf (Y ⊔ R)) (R.subgroupOf (Y ⊔ R)) := by
    rw [Subgroup.disjoint_def]
    intro x hxY hxR
    have : (x : G) ∈ Y ⊓ R := ⟨hxY, hxR⟩
    rw [hd, Subgroup.mem_bot] at this
    exact Subtype.ext this
  have hmul : ((Y.subgroupOf (Y ⊔ R) : Subgroup ↥(Y ⊔ R)) : Set ↥(Y ⊔ R)) *
      ((R.subgroupOf (Y ⊔ R) : Subgroup ↥(Y ⊔ R)) : Set ↥(Y ⊔ R)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro s
    have hs : (s : G) ∈ ((Y ⊔ R : Subgroup G) : Set G) := s.2
    rw [hcoe] at hs
    obtain ⟨y, hy, r, hr, hyr⟩ := hs
    refine ⟨⟨y, hY hy⟩, ?_, ⟨r, hR hr⟩, ?_, Subtype.ext hyr⟩
    · exact hy
    · exact hr
  have hcomp := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj hmul
  have h1 := hcomp.card_mul_card
  have e1 : Nat.card (Y.subgroupOf (Y ⊔ R)) = Nat.card Y :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hY).toEquiv
  have e2 : Nat.card (R.subgroupOf (Y ⊔ R)) = Nat.card R :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hR).toEquiv
  rw [e1, e2] at h1
  exact h1.symm

end CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound
