module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace CFSG.GorensteinWalter

public lemma dihedralGroup_cases {n : ℕ} (x : DihedralGroup n) :
    (∃ i : ZMod n, x = DihedralGroup.r i) ∨ ∃ i : ZMod n, x = DihedralGroup.sr i := by
  cases hx : DihedralGroup.equivSum x with
  | inl i =>
      left
      refine ⟨i, ?_⟩
      have h1 : x = (DihedralGroup.equivSum.symm) (DihedralGroup.equivSum x) :=
        (DihedralGroup.equivSum.symm_apply_apply x).symm
      rw [hx] at h1
      simpa [DihedralGroup.equivSum] using h1
  | inr i =>
      right
      refine ⟨i, ?_⟩
      have h1 : x = (DihedralGroup.equivSum.symm) (DihedralGroup.equivSum x) :=
        (DihedralGroup.equivSum.symm_apply_apply x).symm
      rw [hx] at h1
      simpa [DihedralGroup.equivSum] using h1

end CFSG.GorensteinWalter

namespace CFSG.GorensteinWalter

public lemma r_mem_zpowers_r_one {n : ℕ} [NeZero n] (i : ZMod n) :
    DihedralGroup.r i ∈ Subgroup.zpowers (DihedralGroup.r 1 : DihedralGroup n) := by
  refine ⟨i.val, ?_⟩
  change (DihedralGroup.r 1 : DihedralGroup n) ^ i.val = DihedralGroup.r i
  rw [DihedralGroup.r_one_pow]
  congr 1
  exact ZMod.natCast_zmod_val i

end CFSG.GorensteinWalter

namespace CFSG

open DihedralGroup in
public theorem dihedral4_involution (g : DihedralGroup 4) (h2 : g ^ 2 = 1) (h1 : g ≠ 1)
    (hz : g ≠ r 2) : ∃ j, g = sr j := by
  revert g; decide

end CFSG

namespace CFSG.LocalAnalysis.EvenBN.Tits.N.S16A.Grp
open Subgroup

public theorem index_zpowers_r_one (n : ℕ) [NeZero n] :
    (zpowers (DihedralGroup.r (1 : ZMod n))).index = 2 := by
  have h1 := Subgroup.card_mul_index (zpowers (DihedralGroup.r (1 : ZMod n)))
  rw [Nat.card_zpowers, DihedralGroup.orderOf_r_one, DihedralGroup.nat_card] at h1
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  exact Nat.eq_of_mul_eq_mul_left hn (by rw [h1, mul_comm])

end CFSG.LocalAnalysis.EvenBN.Tits.N.S16A.Grp

namespace CFSG.ComponentClassification.GSThmB.A10T

public theorem r_two_comm :
    ∀ x : DihedralGroup 4, DihedralGroup.r 2 * x = x * DihedralGroup.r 2 := by
  decide

end CFSG.ComponentClassification.GSThmB.A10T
