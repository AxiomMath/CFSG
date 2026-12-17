module

public import CFSG.Open.Defs
import CFSG.Assembly.Subnormal
import CFSG.Mathlib.GroupTheory.OrderOfElement

namespace CFSG.ClassicalInvolution.Q3
open CFSG.Open
open scoped MatrixGroups
variable {Y : Type*} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem isSubnormal_mem_of_pow_eq_one {H K : Subgroup Y} (h : IsSubnormal H K) {p : ℕ}
    (hp : p.Prime) (hidx : ¬ p ∣ H.relIndex K) {x : Y} (hxK : x ∈ K) {k : ℕ}
    (hk : x ^ (p ^ k) = 1) : x ∈ H := by
  induction h with
  | refl => exact hxK
  | @step H M K hHM hN hMK ih =>
    have hmul := Subgroup.relIndex_mul_relIndex H M K hHM (IsSubnormal.le hMK)
    have hHM' : ¬ p ∣ H.relIndex M := fun hd => hidx (hmul ▸ Dvd.dvd.mul_right hd _)
    have hMK' : ¬ p ∣ M.relIndex K := fun hd => hidx (hmul ▸ Dvd.dvd.mul_left hd _)
    exact mem_of_normal_of_not_dvd_relIndex hN hp hHM' (ih hMK' hxK) hk

end CFSG.ClassicalInvolution.Q3
