module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Torsor.Defs
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

namespace CFSG
variable {C : Type*} [Group C] [Finite C]

omit [Finite C] in
public theorem card_sup_mul_card_inf_of_comm {A B : Subgroup C} (hcomm : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
  let μ : A × B →* C :=
    MonoidHom.noncommCoprod A.subtype B.subtype fun x y => hcomm x x.2 y y.2
  have hμ : ∀ x : A × B, μ x = (x.1 : C) * x.2 := fun _ => rfl
  have hrange : μ.range = A ⊔ B := by
    refine (MonoidHom.noncommCoprod_range A.subtype B.subtype _).trans ?_
    rw [Subgroup.range_subtype, Subgroup.range_subtype]
  have hker : Nat.card μ.ker = Nat.card ↥(A ⊓ B) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨(x.1.1 : C), x.1.1.2, ?_⟩
        invFun := fun z => ⟨(⟨z, z.2.1⟩, ⟨(z : C)⁻¹, B.inv_mem z.2.2⟩), ?_⟩
        left_inv := fun x => ?_
        right_inv := fun z => rfl }
    · have h := x.2
      rw [MonoidHom.mem_ker, hμ, mul_eq_one_iff_eq_inv] at h
      rw [h]
      exact B.inv_mem x.1.2.2
    · rw [MonoidHom.mem_ker, hμ]
      exact mul_inv_cancel _
    · have h := x.2
      rw [MonoidHom.mem_ker, hμ, mul_eq_one_iff_inv_eq] at h
      exact Subtype.ext (Prod.ext rfl (Subtype.ext h))
  have h := Subgroup.card_ker_mul_card_range μ
  rw [hrange, hker, Nat.card_prod] at h
  rwa [mul_comm]

end CFSG

namespace CFSG.Quasithin.SzR1.MNU.Norm
variable {G : Type*} [Group G]

public theorem eq_or_eq_of_relIndex_prime {p : ℕ} (hp : p.Prime) {A B H : Subgroup G}
    (hAB : A.relIndex B = p) (hAH : A ≤ H) (hHB : H ≤ B) : H = A ∨ H = B := by
  have h := Subgroup.relIndex_mul_relIndex A H B hAH hHB
  rw [hAB] at h
  rcases (Nat.dvd_prime hp).mp (Dvd.intro _ h) with h1 | h1
  · exact Or.inl (le_antisymm (Subgroup.relIndex_eq_one.mp h1) hAH)
  · refine Or.inr (le_antisymm hHB (Subgroup.relIndex_eq_one.mp ?_))
    rw [h1] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos (h.trans (mul_one p).symm)

end CFSG.Quasithin.SzR1.MNU.Norm

namespace CFSG.OddStandard.Harada75
open Subgroup
open scoped commutatorElement
variable {S : Type} [Group S]

public theorem inv_mul_mem_of_card [Finite S] {H K : Subgroup S} (hHK : H ≤ K)
    (hcard : Nat.card K = 2 * Nat.card H) {x y : S} (hx : x ∈ K) (hy : y ∈ K) (hxH : x ∉ H)
    (hyH : y ∉ H) : x⁻¹ * y ∈ H := by
  have h1 := Subgroup.relIndex_mul_card (H := H) (K := K)
  rw [inf_eq_left.mpr hHK, hcard] at h1
  have hpos : 0 < Nat.card H := Nat.card_pos
  have h2 : H.relIndex K = 2 := by
    have : H.relIndex K * Nat.card H = 2 * Nat.card H := h1
    exact Nat.eq_of_mul_eq_mul_right hpos this
  obtain ⟨a, ha, hall⟩ := Subgroup.relIndex_eq_two_iff'.mp h2
  have hax : a * x ∈ H := by
    rcases hall x hx with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hxH
  have hay : a * y ∈ H := by
    rcases hall y hy with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h hyH
  have := H.mul_mem (H.inv_mem hax) hay
  simpa [mul_assoc] using this

end CFSG.OddStandard.Harada75

namespace CFSG

public theorem card_sup_le {A : Type*} [CommGroup A] [Finite A] (U V : Subgroup A) :
    Nat.card ↥(U ⊔ V) ≤ Nat.card U * Nat.card V := by
  have h1 := Subgroup.relIndex_mul_card U (U ⊔ V)
  rw [inf_eq_left.mpr le_sup_left, Subgroup.relIndex_sup_left] at h1
  rw [← h1, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd Nat.card_pos (Subgroup.relIndex_dvd_card _ _))

end CFSG

namespace CFSG

public theorem card_sup_mul_card_inf_of_forall_commute {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hc : ∀ a ∈ H, ∀ b ∈ K, a * b = b * a) :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  have hcomm : ∀ (m : H) (n : K), Commute (H.subtype m) (K.subtype n) :=
    fun m n => hc m m.2 n n.2
  set φ : (H × K) →* G := MonoidHom.noncommCoprod H.subtype K.subtype hcomm with hφdef
  have hrange : φ.range = H ⊔ K := by
    rw [hφdef, MonoidHom.noncommCoprod_range, Subgroup.range_subtype, Subgroup.range_subtype]
  have hφ : ∀ x : H × K, φ x = (x.1 : G) * (x.2 : G) := fun x => by
    rw [hφdef, MonoidHom.noncommCoprod_apply]; rfl
  have key : ∀ x : φ.ker, (x.1.1 : G) * (x.1.2 : G) = 1 := fun x => by
    rw [← hφ]; exact x.2
  have hK : ∀ x : φ.ker, (x.1.1 : G) ∈ K := by
    intro x
    have h2 : (x.1.2 : G) = (x.1.1 : G)⁻¹ := eq_inv_of_mul_eq_one_right (key x)
    have h3 : (x.1.1 : G) = (x.1.2 : G)⁻¹ := by rw [h2, inv_inv]
    rw [h3]; exact K.inv_mem x.1.2.2
  let e : φ.ker ≃ ↥(H ⊓ K) :=
    { toFun := fun x => ⟨(x.1.1 : G), x.1.1.2, hK x⟩
      invFun := fun y => ⟨(⟨(y : G), y.2.1⟩, ⟨(y : G)⁻¹, K.inv_mem y.2.2⟩), by
        rw [MonoidHom.mem_ker, hφ]; simp⟩
      left_inv := by
        intro x
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact (eq_inv_of_mul_eq_one_right (key x)).symm
      right_inv := fun y => rfl }
  have h1 := Subgroup.card_mul_index φ.ker
  rw [Subgroup.index_ker, hrange, Nat.card_prod, Nat.card_congr e] at h1
  rw [mul_comm]
  exact h1

end CFSG

namespace CFSG.FeitThompson

public theorem natCard_comap_of_surjective {G H : Type*} [Group G] [Group H] [Finite G]
    {f : G →* H} (hf : Function.Surjective f) (B : Subgroup H) :
    Nat.card (B.comap f) = Nat.card B * Nat.card f.ker := by
  have hfin : Finite H := Finite.of_surjective f hf
  have hidx : B.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have h1 : Nat.card (B.comap f) * B.index = Nat.card G := by
    rw [← Subgroup.index_comap_of_surjective B hf]; exact Subgroup.card_mul_index _
  have h2 : Nat.card f.ker * Nat.card H = Nat.card G := by
    have h : f.ker.index = Nat.card H := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective f hf, Subgroup.card_top]
    rw [← h]; exact Subgroup.card_mul_index _
  have h3 : Nat.card B * B.index = Nat.card H := Subgroup.card_mul_index _
  refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hidx) ?_
  rw [h1, ← h2, ← h3]; ring

end CFSG.FeitThompson
