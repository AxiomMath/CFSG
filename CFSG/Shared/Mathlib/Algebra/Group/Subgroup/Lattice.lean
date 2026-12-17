module

public import Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

namespace CFSG.RankThree.CentralCover
variable {T : Type*} [Group T]

public theorem pow_eq_one_of_mem_closure {S : Set T} (hS : ∀ s ∈ S, ∀ t ∈ S, Commute s t) {n : ℕ}
    (hSn : ∀ s ∈ S, s ^ n = 1) {x : T} (hx : x ∈ Subgroup.closure S) : x ^ n = 1 := by
  induction hx using Subgroup.closure_induction with
  | mem s hs => exact hSn s hs
  | one => exact one_pow n
  | mul a b ha hb iha ihb =>
    rw [(commute_of_mem_closure_pairwise hS ha hb).mul_pow, iha, ihb, one_mul]
  | inv a ha iha => rw [inv_pow, iha, inv_one]

end CFSG.RankThree.CentralCover

namespace CFSG.ComponentClassification.StandardRecognition
open Subgroup
variable {G : Type*} [Group G] {t : G} {p : G}

public theorem commute_and_mul_self_of_mem_closure_pair (htt : t * t = 1) (hpp : p * p = 1)
    (htp : t * p = p * t) {x y : G} (hx : x ∈ Subgroup.closure ({t, p} : Set G))
    (hy : y ∈ Subgroup.closure ({t, p} : Set G)) : x * y = y * x ∧ x * x = 1 := by
  have htt' : ∀ y, t * (t * y) = y := fun y => by rw [← mul_assoc, htt, one_mul]
  have hpt : p * t = t * p := htp.symm
  have hpt' : ∀ y, p * (t * y) = t * (p * y) := fun y => by rw [← mul_assoc, hpt, mul_assoc]
  rw [mem_four_iff htt hpp htp] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [mul_assoc, one_mul, mul_one, htt, hpp, htt', hpt, hpt', and_self]

end CFSG.ComponentClassification.StandardRecognition
