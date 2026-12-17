module

public import CFSG.RankThree.PartTwo.Sec15.Item1515ResProofA7
import CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating
import CFSG.Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import CFSG.Mathlib.Dynamics.PeriodicPts.Lemmas
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.RankThree.PartTwo.Sec15

namespace Proof15Res2

theorem eq_one_of_pow_three_of_commute {s y : Equiv.Perm (Fin 7)} (hs : s ^ 3 = 1)
    (hy : orderOf y = 5) (hc : Commute s y) : s = 1 := by
  by_contra hs1
  have h3 : orderOf s = 3 := orderOf_eq_prime hs hs1
  have h15 := hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [h3, hy]; norm_num)
  rw [h3, hy] at h15
  exact orderOf_ne_fifteen _ h15

end Proof15Res2

theorem ks1515A7Aut : KS1515A7Aut := by
  intro Q _ hQ σ hσ3 x hx5 hσx
  obtain ⟨φ⟩ := hQ
  have hbij := CFSG.GroupTheory.AutAlternating.aut_alternatingGroup_bijective_conj 7
    (by norm_num) (by norm_num)
  set τ : MulAut (alternatingGroup (Fin 7)) := (φ.symm.trans σ).trans φ with hτ
  have hτa : ∀ a, τ a = φ (σ (φ.symm a)) := fun a => rfl
  obtain ⟨s, hs⟩ := hbij.2 τ
  have hτ3 : τ ^ 3 = 1 := by
    ext a
    simp only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply, hτa,
      MulEquiv.symm_apply_apply, hσ3, MulEquiv.apply_symm_apply]
  have hs3 : s ^ 3 = 1 := hbij.1 (by rw [map_pow, hs, hτ3, map_one])
  have hτy : τ (φ x) = φ x := by rw [hτa, MulEquiv.symm_apply_apply, hσx]
  have hcomm : Commute s ((φ x : alternatingGroup (Fin 7)) : Equiv.Perm (Fin 7)) := by
    have h := congrArg (fun t : alternatingGroup (Fin 7) => (t : Equiv.Perm (Fin 7)))
      (DFunLike.congr_fun hs (φ x))
    simp only [MulAut.conjNormal_apply, hτy] at h
    exact mul_inv_eq_iff_eq_mul.mp h
  have hy5 : orderOf ((φ x : alternatingGroup (Fin 7)) : Equiv.Perm (Fin 7)) = 5 := by
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, hx5]
  have hs1 := Proof15Res2.eq_one_of_pow_three_of_commute hs3 hy5 hcomm
  have hτ1 : τ = 1 := by rw [← hs, hs1, map_one]
  intro q
  have h := DFunLike.congr_fun hτ1 (φ q)
  rw [hτa, MulEquiv.symm_apply_apply, MulAut.one_apply] at h
  exact φ.injective h

end CFSG.RankThree.PartTwo.Sec15
