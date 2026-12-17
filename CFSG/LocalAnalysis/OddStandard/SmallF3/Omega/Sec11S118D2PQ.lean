module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec11L117Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem sec11d2_mem_Qi [Finite G] (hP5 : Asc82FactPockets5) (hC5 : Asc82FactCentZ5)
    {t : G} {L S : Subgroup G} {z : G} {K1 K2 : Subgroup G} (hpsp : IsPSp43 L)
    (hctx : Sec10Ctx G t L S z K1 K2) {q : G} (hq : q ∈ secQ K1 K2) (hq2 : q * q = z) :
    q ∈ twoCoreIn K1 ∨ q ∈ twoCoreIn K2 := by
  obtain ⟨e1⟩ := (sec10KS_equiv hP5 hC5 hpsp hctx).1
  obtain ⟨e2⟩ := (sec10KS_equiv hP5 hC5 hpsp hctx).2
  have hsup := sec10KS_twoCore_sup hP5 hC5 hpsp hctx
  have hcommQ : ∀ a ∈ twoCoreIn K1, ∀ b ∈ twoCoreIn K2, a * b = b * a := fun a ha b hb =>
    sec10Z_comm hP5 hpsp hctx a (twoCoreIn_le K1 ha) b (twoCoreIn_le K2 hb)
  obtain ⟨q1, hq1, q2, hq2m, hqeq⟩ :=
    LocalAnalysis.RankThreeTheoremC.u3l42_decomp hcommQ (by rw [← hsup]; exact hq)
  have hq1K1 : q1 ∈ K1 := twoCoreIn_le K1 hq1
  have hq2K2 : q2 ∈ K2 := twoCoreIn_le K2 hq2m
  have hz2 : orderOf z = 2 := hctx.toSec10Z.pocket.1
  obtain ⟨-, hzsq, -, -, hz1⟩ := sec11_invols hctx
  have hzK1 : z ∈ K1 := hctx.pocket1.1
  have hzK2 : z ∈ K2 := hctx.pocket2.1
  have hzQ1 : z ∈ twoCoreIn K1 := mem_twoCoreIn_of_orderOf_eq_two e1 hzK1 hz2
  have hzQ2 : z ∈ twoCoreIn K2 := mem_twoCoreIn_of_orderOf_eq_two e2 hzK2 hz2
  have hsq : q * q = (q1 * q1) * (q2 * q2) := by
    rw [hqeq]
    calc (q1 * q2) * (q1 * q2) = q1 * (q2 * q1) * q2 := by group
      _ = q1 * (q1 * q2) * q2 := by rw [← hcommQ q1 hq1 q2 hq2m]
      _ = (q1 * q1) * (q2 * q2) := by group
  have h1 : q1 * q1 ∈ zpowers z := (sec10KS_Qi_elem hP5 hC5 hpsp hctx q1 hq1 q1 hq1).2
  have h2 : q2 * q2 ∈ zpowers z :=
    (sec10KS_Qi_elem hP5 hC5 hpsp hctx.swap q2 hq2m q2 hq2m).2
  rcases CFSG.eq_one_or_eq_of_mem_zpowers_of_mul_self hzsq h1 with e1' | e1' <;>
    rcases CFSG.eq_one_or_eq_of_mem_zpowers_of_mul_self hzsq h2 with e2' | e2'
  · exfalso
    rw [e1', e2', one_mul] at hsq
    exact hz1 (hq2.symm.trans hsq)
  · right
    have hq1z : q1 ∈ zpowers z := mem_zpowers_of_mul_self_eq_one e1 hzK1 hz2 hq1K1 e1'
    rw [hqeq]
    exact Subgroup.mul_mem _ (zpowers_le.mpr hzQ2 hq1z) hq2m
  · left
    have hq2z : q2 ∈ zpowers z := mem_zpowers_of_mul_self_eq_one e2 hzK2 hz2 hq2K2 e2'
    rw [hqeq]
    exact Subgroup.mul_mem _ hq1 (zpowers_le.mpr hzQ1 hq2z)
  · exfalso
    rw [e1', e2', hzsq] at hsq
    exact hz1 (hq2.symm.trans hsq)

theorem sec11d2_swap_Q1 [Finite G] (hP5 : Asc82FactPockets5) (hC5 : Asc82FactCentZ5)
    {t : G} {L S : Subgroup G} {z : G} {K1 K2 : Subgroup G} (hpsp : IsPSp43 L)
    (hctx : Sec10Ctx G t L S z K1 K2) {a q : G} (hswap : CFSG.conjugate K1 a = K2)
    (hq : q ∈ twoCoreIn K1) (hq2 : q * q = z) (hz2 : z * z = 1) (hz1 : z ≠ 1)
    (hzc : ∀ b ∈ twoCoreIn K1, b * z = z * b) :
    (a⁻¹ * q * a) * q = q * (a⁻¹ * q * a) ∧ a⁻¹ * q * a ≠ q ∧ a⁻¹ * q * a ≠ q * z := by
  have hcomm : ∀ x ∈ twoCoreIn K1, ∀ y ∈ twoCoreIn K2, x * y = y * x := fun x hx y hy =>
    sec10Z_comm hP5 hpsp hctx x (twoCoreIn_le K1 hx) y (twoCoreIn_le K2 hy)
  have hqa : a⁻¹ * q * a ∈ twoCoreIn K2 := sec11_twoCoreIn_conj hswap hq
  have hcentral : ∀ y ∈ twoCoreIn K2, y = q ∨ y = q * z → False := by
    intro y hy hyq
    have hcq : ∀ b ∈ twoCoreIn K1, q * b = b * q := by
      intro b hb
      rcases hyq with hyq | hyq
      · rw [hyq] at hy
        exact (hcomm b hb q hy).symm
      · rw [hyq] at hy
        have h1 := hcomm b hb (q * z) hy
        have h2 : (b * q) * z = (q * b) * z := by
          calc (b * q) * z = b * (q * z) := by group
            _ = (q * z) * b := h1
            _ = q * (z * b) := by group
            _ = q * (b * z) := by rw [hzc b hb]
            _ = (q * b) * z := by group
        exact (mul_right_cancel h2).symm
    have hqz : q ∈ zpowers z := sec10KS_Qi_center hP5 hC5 hpsp hctx q hq hcq
    exact hz1 (hq2.symm.trans (mul_self_of_mem_zpowers hz2 hqz))
  refine ⟨(hcomm q hq _ hqa).symm, fun h => hcentral _ hqa (Or.inl h),
    fun h => hcentral _ hqa (Or.inr h)⟩

theorem sec11d2_swap_Q [Finite G] (hP5 : Asc82FactPockets5) (hC5 : Asc82FactCentZ5)
    {t : G} {L S : Subgroup G} {z : G} {K1 K2 : Subgroup G} (hpsp : IsPSp43 L)
    (hctx : Sec10Ctx G t L S z K1 K2) {a q : G} (hswap : CFSG.conjugate K1 a = K2)
    (haa : a * a = 1) (hq : q ∈ secQ K1 K2) (hq2 : q * q = z)
    (hQz : ∀ y ∈ secQ K1 K2, y * z = z * y) :
    (a⁻¹ * q * a) * q = q * (a⁻¹ * q * a) ∧ a⁻¹ * q * a ≠ q ∧ a⁻¹ * q * a ≠ q * z := by
  obtain ⟨-, hz2, -, -, hz1⟩ := sec11_invols hctx
  have hsup := sec10KS_twoCore_sup hP5 hC5 hpsp hctx
  rcases sec11d2_mem_Qi hP5 hC5 hpsp hctx hq hq2 with h | h
  · exact sec11d2_swap_Q1 hP5 hC5 hpsp hctx hswap h hq2 hz2 hz1
      (fun b hb => hQz b (by rw [hsup]; exact Subgroup.mem_sup_left hb))
  · exact sec11d2_swap_Q1 hP5 hC5 hpsp hctx.swap (sec11_conjugate_swap haa hswap) h hq2 hz2
      hz1 (fun b hb => hQz b (by rw [hsup]; exact Subgroup.mem_sup_right hb))

end CFSG.OddStandard.SmallF3.Omega
