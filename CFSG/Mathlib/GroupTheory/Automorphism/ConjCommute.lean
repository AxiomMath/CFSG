module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG

private theorem exists_mem_range_mul_pow {G : Type*} [Group G] {u f : MulAut G}
    (hu : u ∈ (MulAut.conj : G →* MulAut G).range) (j : ℕ) :
    ∃ d ∈ (MulAut.conj : G →* MulAut G).range, (u * f) ^ j = d * f ^ j := by
  let N := (MulAut.conj : G →* MulAut G).range
  have hN : N.Normal := mulAut_conj_range_normal
  let q : MulAut G →* MulAut G ⧸ N := QuotientGroup.mk' N
  have huq : q u = 1 := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hu
  have hq : q ((u * f) ^ j) = q (f ^ j) := by
    rw [map_pow, map_mul, huq, one_mul, map_pow]
  refine ⟨(u * f) ^ j * (f ^ j)⁻¹, ?_, by group⟩
  change (u * f) ^ j * (f ^ j)⁻¹ ∈ N
  rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hq, mul_inv_cancel]

theorem exists_eq_conj_mul_pow_of_eq_mul {G : Type*} [Group G] {p n k : ℕ} (hp : p.Prime)
    (hn : n ≠ 0) {a u f : MulAut G} (hu : u ∈ (MulAut.conj : G →* MulAut G).range)
    (ha : a ^ p ^ k = 1) (haeq : a = u * f) :
    ∃ (ρ : G) (j e : ℕ), n ∣ p ^ e * j ∧ a = MulAut.conj ρ * f ^ j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have ha1 : a = 1 := by simpa using ha
    exact ⟨1, 0, 0, by simp, by rw [ha1]; simp⟩
  obtain ⟨e, n', hn'p, hn_eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hcop : Nat.Coprime n' (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hn'p).symm.pow_right k
  obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop
    (Nat.one_lt_pow hk0.ne' hp.one_lt)
  have haa : a = a ^ (n' * c) := by
    rw [pow_eq_pow_mod (n' * c) ha, hc, pow_one]
  obtain ⟨d, hd, hdf⟩ := exists_mem_range_mul_pow hu (n' * c)
  obtain ⟨ρ, hρ⟩ := hd
  refine ⟨ρ, n' * c, e, ?_, ?_⟩
  · rw [hn_eq]
    exact mul_dvd_mul_left _ (dvd_mul_right _ _)
  · rw [haa, haeq, hdf, ← hρ]

end CFSG

end
