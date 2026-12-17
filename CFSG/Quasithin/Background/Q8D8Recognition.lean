module

public import CFSG.RankThree.GroupTheory.SteinbergBMExtraspecialThirtyTwoFive
public import CFSG.GH74.Uniqueness.Section15GL32
public import CFSG.LocalAnalysis.ComponentInitial.QuaternionMatrices
public import CFSG.Quasithin.EmptyFaithful.S1421QA16Cnt
public import CFSG.Quasithin.Background.A3Structure314Excl
public import CFSG.Quasithin.EmptyFaithful.S1421F112
public import CFSG.Monster.B.Short.Extraspecial
public import CFSG.Quasithin.EmptyFaithful.S1421QA16Perf
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic
import CFSG.Mathlib.GroupTheory.SpecificGroups.Quaternion
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.Data.ZMod.Basic
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Shared.GH74.Uniqueness.Section15GL32
import CFSG.Shared.Monster.B.Short.Extraspecial

public section

namespace CFSG.Quasithin.Q8D8Rec

theorem q8d8_gens {W : Type} [Group W] {z x y u v : W}
    (hzz : z * z = 1) (hz1 : z ≠ 1)
    (hx : x * x = z) (hy : y * y = z) (hxy : x * y = z * (y * x))
    (hu : u * u = 1) (hv : v * v = 1) (huv : u * v = z * (v * u))
    (hxu : x * u = u * x) (hxv : x * v = v * x) (hyu : y * u = u * y) (hyv : y * v = v * y) :
    ∃ Q E : Subgroup W, Nonempty (↥Q ≃* QuaternionGroup 2) ∧ Nonempty (↥E ≃* DihedralGroup 4) ∧
      (∀ q ∈ Q, ∀ e ∈ E, q * e = e * q) ∧ Nat.card ↥(Q ⊓ E) = 2 ∧
      x ∈ Q ∧ y ∈ Q ∧ u ∈ E ∧ v ∈ E ∧ z ∈ Q ∧ z ∈ E := by
  have hzu : z * u = u * z := by
    calc z * u = x * (x * u) := by rw [← hx, mul_assoc]
      _ = x * (u * x) := by rw [hxu]
      _ = (u * x) * x := by rw [← mul_assoc, hxu]
      _ = u * z := by rw [mul_assoc, hx]
  obtain ⟨fQ, hQinj, hfQa, hfQxa⟩ := q8d8_q8_hom hzz hz1 hx hy hxy
  obtain ⟨fD, hDinj, hfDr, hfDsr⟩ := q8d8_d8_hom hzz hz1 hzu hu hv huv
  have hr2 : u * v * (u * v) = z := q8d8_uv_sq hzz hzu hu hv huv
  have cxu : Commute x u := hxu
  have cxv : Commute x v := hxv
  have cyu : Commute y u := hyu
  have cyv : Commute y v := hyv
  have cxr : Commute x (u * v) := cxu.mul_right cxv
  have cyr : Commute y (u * v) := cyu.mul_right cyv
  have hcomm : ∀ q d, Commute (fQ q) (fD d) := by
    intro q d
    rcases q with k | k <;> rcases d with m | m
    · rw [hfQa, hfDr]
      exact cxr.pow_pow _ _
    · rw [hfQa, hfDsr]
      exact (cxu.pow_left _).mul_right (cxr.pow_pow _ _)
    · rw [hfQxa, hfDr]
      exact (cyr.pow_right _).mul_left (cxr.pow_pow _ _)
    · rw [hfQxa, hfDsr]
      exact (cyu.mul_left (cxu.pow_left _)).mul_right
        ((cyr.pow_right _).mul_left (cxr.pow_pow _ _))
  have hzQ : z ∈ fQ.range :=
    ⟨QuaternionGroup.a 2, by rw [hfQa, show (2 : ZMod 4).val = 2 from rfl, sq, hx]⟩
  have hzE : z ∈ fD.range :=
    ⟨DihedralGroup.r 2, by rw [hfDr, show (2 : ZMod 4).val = 2 from rfl, sq, hr2]⟩
  have hw : ∀ w ∈ fQ.range ⊓ fD.range, w = 1 ∨ w = z := by
    intro w hw
    obtain ⟨⟨q, rfl⟩, ⟨d, hd⟩⟩ := Subgroup.mem_inf.mp hw
    have hq : ∀ r : QuaternionGroup 2, r * q = q * r := by
      intro r
      apply hQinj
      rw [map_mul, map_mul, ← hd]
      exact (hcomm r d).eq
    rcases q8_center q hq with rfl | rfl
    · left
      exact map_one fQ
    · right
      rw [hfQa, show (2 : ZMod 4).val = 2 from rfl, sq, hx]
  refine ⟨fQ.range, fD.range, ⟨(MonoidHom.ofInjective hQinj).symm⟩,
    ⟨(MonoidHom.ofInjective hDinj).symm⟩, ?_, ?_, ?_, ?_, ?_, ?_, hzQ, hzE⟩
  · rintro _ ⟨q, rfl⟩ _ ⟨d, rfl⟩
    exact (hcomm q d).eq
  · rw [Nat.card_eq_two_iff' (1 : ↥(fQ.range ⊓ fD.range))]
    refine ⟨⟨z, Subgroup.mem_inf.mpr ⟨hzQ, hzE⟩⟩, fun h => hz1 (congrArg Subtype.val h),
      fun w hw1 => ?_⟩
    exact Subtype.ext ((hw w.1 w.2).resolve_left fun h => hw1 (Subtype.ext h))
  · exact ⟨QuaternionGroup.a 1, by
      rw [hfQa, show (1 : ZMod 4).val = 1 from rfl, pow_one]⟩
  · exact ⟨QuaternionGroup.xa 0, by rw [hfQxa, ZMod.val_zero, pow_zero, mul_one]⟩
  · exact ⟨DihedralGroup.sr 0, by rw [hfDsr, ZMod.val_zero, pow_zero, mul_one]⟩
  · refine ⟨DihedralGroup.sr 1, ?_⟩
    rw [hfDsr, show (1 : ZMod 4).val = 1 from rfl, pow_one]
    calc u * (u * v) = (u * u) * v := by rw [mul_assoc]
      _ = v := by rw [hu, one_mul]

open scoped commutatorElement in
theorem q8d8_isQ8D8 {Bg : Type} [Group Bg] [Finite Bg] (V : Subgroup Bg) [V.Normal]
    (hV : CFSG.Quasithin.IsExtraspecial2 2 ↥V) (hA : CFSG.Quasithin.IsAlt 5 (Bg ⧸ V))
    (hperf : commutator Bg = ⊤) :
    ∃ Q E : Subgroup ↥V, Nonempty (↥Q ≃* QuaternionGroup 2) ∧ Nonempty (↥E ≃* DihedralGroup 4) ∧
      (∀ q ∈ Q, ∀ e ∈ E, q * e = e * q) ∧ Q ⊔ E = ⊤ ∧ Nat.card ↥(Q ⊓ E) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨hVe, hVc⟩ := hV
  have hcard : Nat.card ↥V = 32 := by rw [hVc]; norm_num
  have hS : CFSG.IsExtraspecialPGroup 2 ↥V := CFSG.isExtraspecialPGroup_iff_isExtraspecial.mpr hVe
  have hs : IsSimpleGroup (Bg ⧸ V) := by
    obtain ⟨e⟩ := hA
    have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
    exact e.isSimpleGroup
  obtain ⟨z, hz1, hz, hZ⟩ := q8d8_center_two hS.natCard_center
  have hzc : z ∈ Subgroup.center ↥V := hz ▸ Subgroup.mem_zpowers z
  obtain ⟨hz2, -⟩ := CFSG.RankThree.GroupTheory.extraspecial_commutator_eq_one_or hS hz
  have hzz : z * z = 1 := by rw [← sq, ← hz2, pow_orderOf_eq_one]
  have h5 : 5 ∣ Nat.card Bg := by
    have h60 : Nat.card (Bg ⧸ V) = 60 := H13.L32A.C.card_of_isAlt_five hA
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup V
    rw [h60, hcard] at h
    exact ⟨384, by omega⟩
  obtain ⟨c, hc5⟩ := exists_prime_orderOf_dvd_card' (G := Bg) 5 h5
  have hc : c ^ 5 = 1 := hc5 ▸ pow_orderOf_eq_one c
  have hcV : c ∉ V := fun h => by
    have := orderOf_dvd_natCard (⟨c, h⟩ : ↥V)
    rw [Subgroup.orderOf_mk, hc5, hcard] at this
    omega
  obtain ⟨hCV, hwfix⟩ := ASVolI.burnsideA314_card_inf_centralizer V hcard hS hs hperf hc hcV hz1 hz hZ
  let α : MulAut ↥V := MulAut.conjNormal c
  have hαapp : ∀ s : ↥V, ((α s : ↥V) : Bg) = c * (s : Bg) * c⁻¹ := fun s =>
    MulAut.conjNormal_apply c s
  have hαfix : ∀ s : ↥V, α s = s → s ∈ Subgroup.center ↥V := fun s h =>
    hCV s (by rw [← hαapp, h])
  have hαz : α z = z := Subtype.ext (by rw [hαapp]; exact hwfix z hzc)
  have hα5 : α ^ 5 = 1 := by
    rw [← map_pow, hc, map_one]
  have hα1 : α ≠ 1 := by
    intro h
    have hcen : Subgroup.center ↥V = ⊤ := by
      rw [eq_top_iff]
      intro s _
      exact hαfix s (by rw [h]; rfl)
    have h32 := hS.natCard_center
    rw [hcen, Subgroup.card_top, hcard] at h32
    omega
  have hα : orderOf α = 5 := orderOf_eq_prime hα5 hα1
  have hfix : ∀ s : ↥V, ((α s : ↥V) : ↥V ⧸ Subgroup.center ↥V) = (s : ↥V ⧸ Subgroup.center ↥V) →
      s ∈ Subgroup.center ↥V := by
    intro s hsq
    have hw : (α s)⁻¹ * s ∈ Subgroup.center ↥V := QuotientGroup.eq.mp hsq
    rcases hZ _ hw with h1 | h1
    · apply hαfix
      exact inv_mul_eq_one.mp h1
    · exfalso
      have hαs : α s = s * z := by
        have h2 : s = α s * z := by
          calc s = α s * ((α s)⁻¹ * s) := by group
            _ = α s * z := by rw [h1]
        calc α s = α s * z * z := by rw [mul_assoc, hzz, mul_one]
          _ = s * z := by rw [← h2]
      have hpow : ∀ n : ℕ, (α ^ n) s = s * z ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', MulAut.mul_apply, ih, map_mul, hαs, map_pow, hαz, mul_assoc, ← pow_succ']
      have h5s := hpow 5
      rw [hα5, MulAut.one_apply] at h5s
      have hz5 : z ^ 5 = z := by
        calc z ^ 5 = (z * z) * (z * z) * z := by
              rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, pow_succ, pow_add, sq]
          _ = z := by rw [hzz, one_mul, one_mul]
      rw [hz5] at h5s
      have : z = 1 := by
        have h3 : s * z = s * 1 := by rw [mul_one, ← h5s]
        exact mul_left_cancel h3
      exact hz1 this
  obtain ⟨-, x, y, u, v, hbij, hx2, hy2, hu2, hv2, hxy, huv, hxu, hxv, hyu, hyv, -⟩ :=
    CFSG.RankThree.GroupTheory.SteinbergBM.extraspecial_thirty_two_five_recognition hS hcard hz α
      hα hfix
  have hgen : Subgroup.closure ({x, y, u, v} : Set ↥V) = ⊤ :=
    q8d8_closure_top (by
      rw [← hx2]
      exact pow_mem (Subgroup.subset_closure (by simp)) 2) hZ hbij
  have hxx : x * x = z := by rw [← sq, hx2]
  have hyy : y * y = z := by rw [← sq, hy2]
  have huu : u * u = 1 := by rw [← sq, hu2]
  have hvv : v * v = 1 := by rw [← sq, hv2]
  have hcom : ∀ a b : ↥V, ⁅a, b⁆ = z → a * b = z * (b * a) := fun a b h => by
    calc a * b = ⁅a, b⁆ * (b * a) := by rw [commutatorElement_def]; group
      _ = z * (b * a) := by rw [h]
  obtain ⟨Q, E, hQ, hE, hQE, hn, hxQ, hyQ, huE, hvE, -, -⟩ := q8d8_gens hzz hz1 hxx hyy
    (hcom x y hxy) huu hvv (hcom u v huv)
    (commutatorElement_eq_one_iff_mul_comm.mp hxu) (commutatorElement_eq_one_iff_mul_comm.mp hxv)
    (commutatorElement_eq_one_iff_mul_comm.mp hyu) (commutatorElement_eq_one_iff_mul_comm.mp hyv)
  refine ⟨Q, E, hQ, hE, hQE, ?_, hn⟩
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro w (rfl | rfl | rfl | rfl)
  · exact Subgroup.mem_sup_left hxQ
  · exact Subgroup.mem_sup_left hyQ
  · exact Subgroup.mem_sup_right huE
  · exact Subgroup.mem_sup_right hvE

theorem isQ8D8_of_perfect_alt5 {X : Type} [Group X] [Finite X] (V : Subgroup X) [V.Normal]
    (hV : CFSG.Quasithin.IsExtraspecial2 2 ↥V) (hA : CFSG.Quasithin.IsAlt 5 (X ⧸ V))
    (hperf : commutator X = ⊤) : CFSG.Quasithin.IsQ8D8 ↥V := by
  obtain ⟨Q, E, hQ, hE, hQE, hsup, -⟩ := q8d8_isQ8D8 V hV hA hperf
  refine ⟨by rw [hV.2]; norm_num, Q, E, ⟨fun q hq => Subgroup.mem_centralizer_iff.mpr
    fun e he => (hQE q hq e he).symm, hsup⟩, hQ, hE⟩

end CFSG.Quasithin.Q8D8Rec
