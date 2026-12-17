module

public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

namespace CFSG.EvenSmallLie.UnitarySix.IsDoubleCover
open Subgroup
variable {G : Type} [Group G] {L : Subgroup G}

public theorem mem_of_conj_mem {l y : G} (hl : l ∈ L) (hy : l * y * l⁻¹ ∈ L) : y ∈ L := by
  have := L.mul_mem (L.mul_mem (L.inv_mem hl) hy) hl
  simpa [mul_assoc] using this

end CFSG.EvenSmallLie.UnitarySix.IsDoubleCover

namespace CFSG

public theorem mem_of_coprime_pow_pow {X : Type*} [Group X] {A : Subgroup X} {x : X} {a b : ℕ}
    (ha : x ^ a ∈ A) (hb : x ^ b ∈ A) (hab : Nat.Coprime a b) : x ∈ A := by
  have h := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at h
  have e : x = (x ^ a) ^ Nat.gcdA a b * (x ^ b) ^ Nat.gcdB a b := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← h, zpow_one]
  rw [e]
  exact A.mul_mem (A.zpow_mem ha _) (A.zpow_mem hb _)

end CFSG

namespace CFSG

public theorem cyc_comm {P : Type*} [Group P] {Y : Subgroup P} (hY : IsCyclic Y)
    {a b : P} (ha : a ∈ Y) (hb : b ∈ Y) : a * b = b * a :=
  congrArg Subtype.val ((IsCyclic.isMulCommutative (α := Y)).is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

end CFSG
