module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity.Finset
import CFSG.Mathlib.Algebra.Group.Int.Units

public section

namespace CFSG.Quasithin.Vol2.Ch11.SecA.C10KG

open Subgroup

variable {X : Type*} [Group X]

theorem commute_of_conj_mem_zpowers_five [Finite X] {x c : X} (hx3 : x ^ 3 = 1)
    (hc5 : orderOf c = 5) (h : x * c * x⁻¹ ∈ zpowers c) : Commute x c := by
  have : Finite (zpowers c) := inferInstance
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).mpr h
  have hk' : c ^ k = x * c * x⁻¹ := hk
  have h3 := conj_pow_eq hk'.symm 3
  rw [hx3, one_mul, inv_one, mul_one] at h3
  have hmod : k ^ 3 % 5 = 1 := by
    have h' : c ^ k ^ 3 = c ^ 1 := by rw [← h3, pow_one]
    have := (pow_eq_pow_iff_modEq.mp h')
    rw [hc5] at this
    exact this
  have hk1 : k % 5 = 1 := by
    have : k ^ 3 % 5 = (k % 5) ^ 3 % 5 := Nat.pow_mod k 3 5
    have hlt : k % 5 < 5 := Nat.mod_lt _ (by norm_num)
    interval_cases hr : k % 5 <;> omega
  have hck : c ^ k = c := by
    rw [← pow_mod_orderOf, hc5, hk1, pow_one]
  change x * c = c * x
  calc x * c = x * c * x⁻¹ * x := by group
    _ = c * x := by rw [← hk', hck]

end CFSG.Quasithin.Vol2.Ch11.SecA.C10KG
