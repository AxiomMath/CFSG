module

public import Init.Classical
public import Init.Core
public import Init.Data.Nat.Div.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.GroupTheory.FixedPointFree

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.FixedPointFree`

Lemmas about notions from `Mathlib.GroupTheory.FixedPointFree` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem huppert_XI_2_1_fixedPointFree_of_odd_card_fixed_triple
    {H : Type*} [Group H] [Finite H]
    (phi : MulAut H) (hodd : Odd (Nat.card H))
    (hfixed3 : ∀ x y z : H,
      phi x = x → phi y = y → phi z = z →
        x = y ∨ x = z ∨ y = z) :
    MonoidHom.FixedPointFree phi := by
  intro x hx
  by_contra hx1
  have hxpow : phi (x ^ 2) = x ^ 2 := by simp [hx]
  rcases hfixed3 1 x (x ^ 2) (by simp) hx hxpow with
    h1x | h1sq | hxsq
  · exact hx1 h1x.symm
  · have hsq : x ^ 2 = 1 := h1sq.symm
    have hord_dvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
    rcases (Nat.dvd_prime Nat.prime_two).mp hord_dvd with hord | hord
    · exact hx1 (orderOf_eq_one_iff.mp hord)
    · exact hodd.not_two_dvd_nat (hord ▸ orderOf_dvd_natCard x)
  · have hx_eq_one : x = 1 := by
      apply mul_left_cancel (a := x)
      simpa [pow_two] using hxsq
    exact hx1 hx_eq_one

end CFSG
