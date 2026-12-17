module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec3L34GC1Simp
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup

theorem l34g_inn_simpleFStar {S : Type} [Group S] [Finite S] (h : SimpleFStarQuotient S) :
    SimpleFStarQuotient ↥((MulAut.conj : S →* MulAut S).range) := by
  have hc : center S = ⊥ := (l34g_simple_of_simpleFStar h).2
  exact l34g_simpleFStar_of_mulEquiv (MonoidHom.ofInjective (conj_inj_of_center_bot hc)) h

theorem l34g_inn_commute_iff {S : Type} [Group S] (h : center S = ⊥) (a : MulAut S) (s : S) :
    MulAut.conj s * a = a * MulAut.conj s ↔ a s = s := by
  have hinj := conj_inj_of_center_bot h
  constructor
  · intro hc
    apply hinj
    rw [← mul_conj_mul_inv a s, ← hc, mul_assoc, mul_inv_cancel, mul_one]
  · intro hs
    have h1 : a * MulAut.conj s * a⁻¹ = MulAut.conj s := by
      rw [mul_conj_mul_inv, hs]
    have h2 : a * MulAut.conj s = MulAut.conj s * a := by
      have := congrArg (fun x : MulAut S => x * a) h1
      simpa [mul_assoc] using this
    exact h2.symm

end CFSG.OddStandard.SmallF3.Omega
