module

public import Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.GroupTheory

theorem card_centralizer_singleton_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (x : G) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) =
      Nat.card (Subgroup.centralizer ({e x} : Set H)) := by
  rw [← map_centralizer_singleton_eq e x, Subgroup.card_map_of_injective e.injective]

theorem ncard_orbit_conjAct_mul_card_centralizer (G : Type*) [Group G] [Finite G] (x : G) :
    (MulAction.orbit (ConjAct G) x).ncard *
      Nat.card (Subgroup.centralizer ({x} : Set G)) = Nat.card G := by
  have h := Subgroup.index_mul_card (H := MulAction.stabilizer (ConjAct G) x)
  rw [MulAction.index_stabilizer, ConjAct.stabilizer_eq_centralizer] at h
  have h1 : Nat.card (Subgroup.centralizer ({ConjAct.toConjAct x} : Set (ConjAct G))) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
    rw [card_centralizer_singleton_mulEquiv (G := ConjAct G) (H := G) ConjAct.ofConjAct
      (ConjAct.toConjAct x)]
    simp only [ConjAct.ofConjAct_toConjAct]
  rw [h1, ← Nat.card_congr ConjAct.toConjAct.toEquiv] at h
  exact h

end CFSG.GroupTheory
