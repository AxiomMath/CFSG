module

public import CFSG.LocalAnalysis.WeakClosure81.W183K3Grp
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.GroupTheory.NoncommCoprod

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open Subgroup

theorem w183k3_odd_card_sup {W : Type*} [Group W] [Finite W] {A B : Subgroup W}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hA : Odd (Nat.card ↥A))
    (hB : Odd (Nat.card ↥B)) : Odd (Nat.card ↥(A ⊔ B)) := by
  apply w183k3_odd_card_of_forall
  intro g hg k hk
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_comm hcomm hg
  have hoa : Odd (orderOf a) := Odd.of_dvd_nat hA (Subgroup.orderOf_dvd_natCard A ha)
  have hob : Odd (orderOf b) := Odd.of_dvd_nat hB (Subgroup.orderOf_dvd_natCard B hb)
  have hcm : Commute a b := hcomm a ha b hb
  have hlcm : Odd (Nat.lcm (orderOf a) (orderOf b)) :=
    Odd.of_dvd_nat (hoa.mul hob) (Nat.lcm_dvd_mul _ _)
  have hodd : Odd (orderOf (a * b)) := Odd.of_dvd_nat hlcm hcm.orderOf_mul_dvd_lcm
  have hcop : (orderOf (a * b)).Coprime (2 ^ k) :=
    (Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)).symm
  exact orderOf_eq_one_iff.mp (Nat.Coprime.eq_one_of_dvd hcop (orderOf_dvd_of_pow_eq_one hk))

end CFSG.LocalAnalysis.WeakClosure81

end
