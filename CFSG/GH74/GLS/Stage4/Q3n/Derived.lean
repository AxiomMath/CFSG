module

public import CFSG.GH74.GLS.Stage4.Q3n.Setting
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.SetTheory.Cardinal.Finite_4

public section

namespace CFSG.GH74.GLS.Stage4.Q3n

open Subgroup


namespace Q3nSetting

variable {G : Type} [Group G] [Finite G] {n : ℕ} (S : Q3nSetting G n)


theorem k_odd : Odd S.k := by
  have h1 := S.k_eq
  have h2 := S.q_mod
  rw [Int.ModEq] at h2
  generalize (3:ℤ)^n = t at h1 h2
  rcases S.ε_pm with h | h <;> rw [h] at h1 h2 <;> (rw [Nat.odd_iff]; omega)

theorem k_ge (hn : 3 ≤ n) : 13 ≤ S.k := by
  have h1 := S.k_eq
  have h3 : (27 : ℤ) ≤ 3 ^ n := by
    calc (27 : ℤ) = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn
  generalize (3:ℤ)^n = t at h1 h3
  rcases S.ε_pm with h | h <;> rw [h] at h1 <;> omega

theorem three_not_dvd_k (hn : 1 ≤ n) : ¬ 3 ∣ S.k := by
  intro hdvd
  have h1 := S.k_eq
  have h3 : (3 : ℤ) ∣ 3 ^ n := dvd_pow_self 3 (by omega)
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨d, hd⟩ := h3
  rcases S.ε_pm with h | h <;> rw [h] at h1 <;> (generalize (3:ℤ)^n = t at h1 hd; omega)


theorem Q_card_odd : Odd (Nat.card S.Q) := by
  rw [S.Q_card]
  exact S.k_odd.pow

theorem odd_of_mem_Q : ∀ x ∈ S.Q, Odd (orderOf x) := by
  intro x hx
  exact Odd.of_dvd_nat S.Q_card_odd (Subgroup.orderOf_dvd_natCard S.Q hx)

theorem exists_mul_of_mem_H : ∀ h ∈ S.H, ∃ u ∈ S.U, ∃ q ∈ S.Q, h = u * q := by
  intro h hh
  have hcomm : ∀ x ∈ S.U, ∀ y ∈ S.Q, x * y = y * x :=
    fun x hx y hy => S.H_comm x (S.U_le_H hx) y (S.Q_le_H hy)
  rw [S.H_eq] at hh
  exact (mem_sup_iff_of_comm' hcomm h).1 hh

theorem card_H : Nat.card S.H = 4 * S.k ^ 2 := by
  have hcomm : ∀ x ∈ S.U, ∀ y ∈ S.Q, x * y = y * x :=
    fun x hx y hy => S.H_comm x (S.U_le_H hx) y (S.Q_le_H hy)
  have := card_sup_eq_mul hcomm S.U_inf_Q
  rw [← S.H_eq, S.U_card, S.Q_card] at this
  exact this

theorem odd_mem_Q : ∀ h ∈ S.H, Odd (orderOf h) → h ∈ S.Q := by
  intro h hh hodd
  obtain ⟨u, hu, q, hq, rfl⟩ := S.exists_mul_of_mem_H h hh
  have hcomm : u * q = q * u := S.H_comm u (S.U_le_H hu) q (S.Q_le_H hq)
  have hqN : q ^ Nat.card S.Q = 1 :=
    orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard S.Q hq)
  obtain ⟨m, hm⟩ := S.Q_card_odd
  have huu : u ^ Nat.card S.Q = u := by
    rw [hm, pow_succ, pow_mul, show u ^ 2 = 1 by rw [pow_two]; exact S.U_exp u hu, one_pow, one_mul]
  have hpow : (u * q) ^ Nat.card S.Q = u := by
    rw [(show Commute u q from hcomm).mul_pow, huu, hqN, mul_one]
  have hdvd : orderOf u ∣ orderOf (u * q) := by
    have := orderOf_pow_dvd (x := u * q) (Nat.card S.Q)
    rwa [hpow] at this
  have hu2 : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact S.U_exp u hu)
  have hodd' : Odd (orderOf u) := Odd.of_dvd_nat hodd hdvd
  have h1 : orderOf u = 1 := by
    have := Nat.le_of_dvd (by norm_num) hu2
    rcases hodd' with ⟨j, hj⟩
    interval_cases hj' : orderOf u <;> omega
  have hu1 : u = 1 := orderOf_eq_one_iff.1 h1
  rw [hu1, one_mul]
  exact hq

theorem exists_ne_one_Q (hk : 2 ≤ S.k) : ∃ q ∈ S.Q, q ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have : S.Q = ⊥ := (Subgroup.eq_bot_iff_forall S.Q).2 hcon
  have h1 : Nat.card S.Q = 1 := by rw [this]; simp
  rw [S.Q_card] at h1
  have : 2 ^ 2 ≤ S.k ^ 2 := Nat.pow_le_pow_left hk 2
  omega

theorem w₀_not_mem_H (hk : 2 ≤ S.k) : S.w₀ ∉ S.H := by
  intro hw
  obtain ⟨q, hq, hq1⟩ := S.exists_ne_one_Q hk
  have h1 := S.w₀_inv q (S.Q_le_H hq)
  have h2 : S.w₀ * q * S.w₀⁻¹ = q := by
    rw [S.H_comm S.w₀ hw q (S.Q_le_H hq)]; group
  rw [h2] at h1
  have hsq : q * q = 1 := by
    calc q * q = q * q⁻¹ := by rw [← h1]
      _ = 1 := mul_inv_cancel q
  have hdvd : orderOf q ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hsq)
  have hodd := S.odd_of_mem_Q q hq
  have h1' : orderOf q = 1 := by
    have := Nat.le_of_dvd (by norm_num) hdvd
    rcases hodd with ⟨j, hj⟩
    interval_cases hj' : orderOf q <;> omega
  exact hq1 (orderOf_eq_one_iff.1 h1')

theorem H_le_centralizer : S.H ≤ Subgroup.centralizer (S.U : Set G) := by
  intro h hh
  rw [Subgroup.mem_centralizer_iff]
  intro u hu
  exact S.H_comm u (S.U_le_H hu) h hh

theorem w₀_mem_centralizer : S.w₀ ∈ Subgroup.centralizer (S.U : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro u hu
  exact (S.w₀_cent u hu).symm

theorem W_conj_Q : ∀ w ∈ S.W, ∀ q ∈ S.Q, w * q * w⁻¹ ∈ S.Q := by
  intro w hw q hq
  have hH := S.N_norm_H w (S.W_norm_U w hw) q (S.Q_le_H hq)
  apply S.odd_mem_Q _ hH
  have hpow : (w * q * w⁻¹) ^ Nat.card S.Q = 1 := by
    rw [show w * q * w⁻¹ = (MulAut.conj w) q from rfl, ← map_pow,
      orderOf_dvd_iff_pow_eq_one.1 (Subgroup.orderOf_dvd_natCard S.Q hq)]
    simp
  exact Odd.of_dvd_nat S.Q_card_odd (orderOf_dvd_iff_pow_eq_one.2 hpow)

end Q3nSetting

end CFSG.GH74.GLS.Stage4.Q3n
