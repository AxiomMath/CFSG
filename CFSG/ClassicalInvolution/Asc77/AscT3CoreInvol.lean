module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum.GCD
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.ClassicalInvolution.Asc77.T3Core

variable {Y : Type} [Group Y]

theorem exists_conj_of_map_eq_of_involutions [Finite Y] {N : Subgroup Y} [N.Normal]
    (hN : Odd (Nat.card N)) {u x : Y} (hu : u * u = 1) (hx : x * x = 1)
    (h : QuotientGroup.mk' N u = QuotientGroup.mk' N x) : ∃ n ∈ N, n * u * n⁻¹ = x := by
  have hux : u * x ∈ N := by
    have h1 : QuotientGroup.mk' N (u * x) = 1 := by
      rw [map_mul, h, ← map_mul, hx, map_one]
    exact (QuotientGroup.eq_one_iff _).mp h1
  have hodd : Odd (orderOf (u * x)) :=
    hN.of_dvd_nat (Subgroup.orderOf_dvd_natCard N hux)
  obtain ⟨k, hk⟩ := exists_conj_eq_of_odd hu hx hodd
  exact ⟨(u * x) ^ k, N.pow_mem hux k, hk⟩

end CFSG.ClassicalInvolution.Asc77.T3Core
