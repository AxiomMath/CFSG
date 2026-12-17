module

public import CFSG.LocalAnalysis.EvenSporadicStandard.TwoHS.GH312.SwapData
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

open Subgroup

namespace CFSG.EvenSporadicStandard.TwoHS.GH312

structure AlmostSimpleLocal (T : Type*) [Group T] (u : T) : Prop where
  orderOf_eq : orderOf u = 2
  exists_alt : ∃ K : Subgroup T, K ≤ centralizer ({u} : Set T) ∧
    Nonempty (↥K ≃* alternatingGroup (Fin 5))
  card_dvd : Nat.card ↥(centralizer ({u} : Set T)) ∣ 960

theorem AlmostSimpleLocal.sixty_dvd {T : Type*} [Group T] {u : T} (h : AlmostSimpleLocal T u) :
    60 ∣ Nat.card ↥(centralizer ({u} : Set T)) := by
  obtain ⟨K, hK, ⟨φ⟩⟩ := h.exists_alt
  have h60 : Nat.card ↥K = 60 := by
    rw [Nat.card_congr φ.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
    norm_num [Nat.factorial]
  rw [← h60]
  exact Subgroup.card_dvd_of_le hK

theorem AlmostSimpleLocal.exists_perfect {T : Type*} [Group T] {u : T} (h : AlmostSimpleLocal T u) :
    ∃ K : Subgroup T, K ≤ centralizer ({u} : Set T) ∧ ⁅K, K⁆ = K ∧ Nat.card ↥K = 60 := by
  obtain ⟨K, hK, ⟨φ⟩⟩ := h.exists_alt
  have : Group.IsPerfect (alternatingGroup (Fin 5)) :=
    ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  have : Group.IsPerfect ↥K :=
    Group.IsPerfect.ofSurjective (f := φ.symm.toMonoidHom) φ.symm.surjective
  refine ⟨K, hK, Subgroup.isPerfect_iff.1 inferInstance, ?_⟩
  rw [Nat.card_congr φ.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
  norm_num [Nat.factorial]

theorem AlmostSimpleLocal.card_dvd_of_le {T : Type*} [Group T] {u : T} (h : AlmostSimpleLocal T u)
    {H : Subgroup T} (hH : H ≤ centralizer ({u} : Set T)) : Nat.card ↥H ∣ 960 :=
  (Subgroup.card_dvd_of_le hH).trans h.card_dvd

theorem AlmostSimpleLocal.map {T Y : Type*} [Group T] [Group Y] {u : T}
    (h : AlmostSimpleLocal T u) (e : T ≃* Y) : AlmostSimpleLocal Y (e u) := by
  have hmap := centralizer_singleton_mulEquiv e u
  refine ⟨?_, ?_, ?_⟩
  · rw [MulEquiv.orderOf_eq]
    exact h.orderOf_eq
  · obtain ⟨K, hK, ⟨φ⟩⟩ := h.exists_alt
    refine ⟨K.map e.toMonoidHom, ?_, ⟨?_⟩⟩
    · rw [hmap]
      exact Subgroup.map_mono hK
    · exact (Subgroup.equivMapOfInjective K e.toMonoidHom e.injective).symm.trans φ
  · rw [card_centralizer_equiv e u]
    exact h.card_dvd

theorem AlmostSimpleLocal.of_altCentralizer_le {X : Type*} [Group X] [Finite X] {u : X}
    (hu : u * u = 1) (hu1 : u ≠ 1)
    (e : ↥(centralizer ({u} : Set X)) ≃* DihedralGroup 4 × Equiv.Perm (Fin 5))
    {T : Subgroup X} (huT : u ∈ T) (hK : altCentralizer e ≤ T) :
    AlmostSimpleLocal ↥T ⟨u, huT⟩ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard := card_centralizer_mk huT
  have hC960 : Nat.card ↥(centralizer ({u} : Set X)) = 960 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, DihedralGroup.nat_card, Nat.card_perm,
      Nat.card_fin]
    norm_num [Nat.factorial]
  refine ⟨?_, ?_, ?_⟩
  · apply orderOf_eq_prime
    · apply Subtype.ext
      simpa [sq] using hu
    · intro h
      exact hu1 (congrArg Subtype.val h)
  · refine ⟨(altCentralizer e).subgroupOf T, ?_, ?_⟩
    · intro k hk
      rw [mem_centralizer_singleton_iff]
      have hkC : (k : X) ∈ centralizer ({u} : Set X) := Subgroup.map_subtype_le _ hk
      exact Subtype.ext (mem_centralizer_singleton_iff.1 hkC)
    · obtain ⟨φ⟩ := nonempty_mulEquiv_alternatingGroup_comap_altSubgroup e
      exact ⟨((Subgroup.subgroupOfEquivOfLe hK).trans
        (Subgroup.equivMapOfInjective _ (centralizer ({u} : Set X)).subtype
          (centralizer ({u} : Set X)).subtype_injective).symm).trans φ⟩
  · rw [hcard, ← hC960]
    exact Subgroup.card_dvd_of_le inf_le_right

end CFSG.EvenSporadicStandard.TwoHS.GH312
