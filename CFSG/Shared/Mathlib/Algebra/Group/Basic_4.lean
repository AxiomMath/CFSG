module

public import Mathlib.Data.ZMod.Basic
import CFSG.Mathlib.Algebra.Group.Basic

namespace CFSG.Holt.H78
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem exists_mem_zpowers_conj_eq_of_odd {t u : G} (ht : t * t = 1) (hu : u * u = 1)
    (hodd : Odd (orderOf (t * u))) : ∃ x ∈ Subgroup.zpowers (t * u), x * t * x⁻¹ = u := by
  obtain ⟨k, hk⟩ := hodd
  refine ⟨(t * u) ^ k, Subgroup.npow_mem_zpowers _ _, ?_⟩
  have hinv := conj_pow_mul_left ht hu k
  have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hu' : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have h2k : (t * u) ^ (k + k) = u * t := by
    have hpow : (t * u) ^ (k + k) * (t * u) = 1 := by
      rw [← pow_succ, ← two_mul, ← hk, pow_orderOf_eq_one]
    rw [eq_inv_of_mul_eq_one_left hpow, mul_inv_rev, hu', ht']
  calc (t * u) ^ k * t * ((t * u) ^ k)⁻¹
      = (t * u) ^ k * (t * t) * (t * u) ^ k * t⁻¹ := by
        rw [← hinv]; simp only [mul_assoc]
    _ = u := by rw [ht, mul_one, ← pow_add, h2k, mul_inv_cancel_right]

end CFSG.Holt.H78

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type*} [Group G]

public theorem uc22p22qc_conj_ne_one {x a : G} (ha : a ≠ 1) : x * a * x⁻¹ ≠ 1 := fun h =>
  ha (qdd_conj_injective (g := x) (by rw [h]; simp))

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.StandardType.ZS

public lemma isConj_of_mul_pow_three {G : Type*} [Group G] {x y : G} (hx : x * x = 1)
    (hy : y * y = 1) (h3 : (x * y) ^ 3 = 1) : IsConj x y :=
  isConj_iff.mpr ⟨x * y, conj_eq_of_cube hx hy h3⟩

end CFSG.StandardType.ZS

namespace CFSG.KS.Fi23Q
variable {G : Type*} [Group G]

public theorem pow_val_add {g : G} (hg : g ^ 3 = 1) (a b : ZMod 3) :
    g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [ZMod.val_add, pow_mod3 hg, pow_add]

end CFSG.KS.Fi23Q
