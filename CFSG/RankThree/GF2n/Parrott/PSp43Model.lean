module

public import CFSG.RankThree.GF2n.Parrott.Basic
public import Certificates.Data.ParrottPSp43
public import CFSG.LocalAnalysis.ComponentClassification.CatFactsSmallPSp43Model
public import Certificates.Certificate946005
public import Certificates.Certificate946016

public section

namespace CFSG.RankThree.GF2n.Parrott

open CFSG.ComponentClassification.CatFactsSmall.PSp43
open CFSG.GH74.KGroups

local notation "P45" => Equiv.Perm (Fin 45)

theorem t_mem_Q : t ∈ QP45.originalSubgroup := by
  rw [QP45_closure]
  exact Subgroup.subset_closure (by simp [t])

theorem t_mem_A : t ∈ QA45.originalSubgroup := by
  rw [QA45_closure]
  exact Subgroup.subset_closure (by simp [t])

theorem u_mem_Q : u ∈ QP45.originalSubgroup :=
  (mem_iff_sift QP45 QP45_ok u).2 Certificates.certificate946005.u_mem_Q

theorem sigma1_mem_Q : sigma1 ∈ QP45.originalSubgroup :=
  (mem_iff_sift QP45 QP45_ok sigma1).2 Certificates.certificate946005.sigma1_mem_Q

theorem sigma2_mem_Q : sigma2 ∈ QP45.originalSubgroup :=
  (mem_iff_sift QP45 QP45_ok sigma2).2 Certificates.certificate946005.sigma2_mem_Q

theorem alpha1_mem_Q : alpha1 ∈ QP45.originalSubgroup :=
  (mem_iff_sift QP45 QP45_ok alpha1).2 Certificates.certificate946005.alpha1_mem_Q

theorem beta1_mem_Q : beta1 ∈ QP45.originalSubgroup :=
  (mem_iff_sift QP45 QP45_ok beta1).2 Certificates.certificate946005.beta1_mem_Q

theorem alpha2_mem_Q : alpha2 ∈ QP45.originalSubgroup :=
  (mem_iff_sift QP45 QP45_ok alpha2).2 Certificates.certificate946005.alpha2_mem_Q

theorem beta2_mem_Q : beta2 ∈ QP45.originalSubgroup :=
  (mem_iff_sift QP45 QP45_ok beta2).2 Certificates.certificate946005.beta2_mem_Q

theorem beta_mem_Q : beta ∈ QP45.originalSubgroup :=
  (mem_iff_sift QP45 QP45_ok beta).2 Certificates.certificate946005.beta_mem_Q

theorem u_mem_A : u ∈ QA45.originalSubgroup :=
  (mem_iff_sift QA45 QA45_ok u).2 Certificates.certificate946005.u_mem_A

theorem v_mem_A : v ∈ QA45.originalSubgroup :=
  (mem_iff_sift QA45 QA45_ok v).2 Certificates.certificate946005.v_mem_A

theorem sigma1_mem_A : sigma1 ∈ QA45.originalSubgroup :=
  (mem_iff_sift QA45 QA45_ok sigma1).2 Certificates.certificate946005.sigma1_mem_A

theorem sigma2_mem_A : sigma2 ∈ QA45.originalSubgroup :=
  (mem_iff_sift QA45 QA45_ok sigma2).2 Certificates.certificate946005.sigma2_mem_A

theorem alpha1_mem_A : alpha1 ∈ QA45.originalSubgroup :=
  (mem_iff_sift QA45 QA45_ok alpha1).2 Certificates.certificate946005.alpha1_mem_A

theorem beta1_mem_A : beta1 ∈ QA45.originalSubgroup :=
  (mem_iff_sift QA45 QA45_ok beta1).2 Certificates.certificate946005.beta1_mem_A

theorem alpha2_mem_A : alpha2 ∈ QA45.originalSubgroup :=
  (mem_iff_sift QA45 QA45_ok alpha2).2 Certificates.certificate946005.alpha2_mem_A

theorem beta2_mem_A : beta2 ∈ QA45.originalSubgroup :=
  (mem_iff_sift QA45 QA45_ok beta2).2 Certificates.certificate946005.beta2_mem_A

theorem beta_mem_A : beta ∈ QA45.originalSubgroup :=
  (mem_iff_sift QA45 QA45_ok beta).2 Certificates.certificate946005.beta_mem_A

theorem v_not_mem_Q : v ∉ QP45.originalSubgroup := by
  rw [mem_iff_sift QP45 QP45_ok v]
  exact Certificates.certificate946005.v_not_mem_Q

section O3Certificate

@[expose] def O3sub : Subgroup P45 where
  carrier := {x | x ∈ O3 ()}
  mul_mem' := by
    intro x y hx hy
    have hxall : (O3 ()).all (fun z => decide (x * z ∈ O3 ())) = true :=
      List.all_eq_true.1 Certificates.certificate946016.o3_mul_closed x hx
    exact of_decide_eq_true (List.all_eq_true.1 hxall y hy)
  one_mem' := Certificates.certificate946016.o3_one_mem
  inv_mem' := by
    intro x hx
    exact of_decide_eq_true (List.all_eq_true.1 Certificates.certificate946016.o3_inv_closed x hx)

@[expose] def s1sub : ↥O3sub := ⟨sigma1, Certificates.certificate946016.sigma1_mem_O3⟩

theorem card_O3sub : Nat.card O3sub = 27 := by
  let e : O3sub ≃ {x // x ∈ (O3 ()).toFinset} :=
    { toFun := fun x => (⟨x.1, List.mem_toFinset.mpr x.2⟩ : {x // x ∈ (O3 ()).toFinset})
      invFun := fun x => (⟨x.1, List.mem_toFinset.mp x.2⟩ : ↥O3sub)
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  calc
    Nat.card O3sub = Nat.card {x // x ∈ (O3 ()).toFinset} := Nat.card_congr e
    _ = ((O3 ()).toFinset).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = (O3 ()).length := by rw [List.toFinset_card_of_nodup Certificates.certificate946016.o3_nodup]
    _ = 27 := Certificates.certificate946016.o3_length

theorem sigma1_mem_center_O3sub : s1sub ∈ Subgroup.center O3sub := by
  rw [Subgroup.mem_center_iff]
  intro y
  have hs1 : (s1sub : P45) = sigma1 := rfl
  apply Subtype.ext
  have hz : decide ((y : P45) * sigma1 = sigma1 * (y : P45)) = true :=
    List.all_eq_true.1 Certificates.certificate946016.O3_le_centralizer_sigma1 (y : P45) y.2
  have hy : (y : P45) * sigma1 = sigma1 * (y : P45) := of_decide_eq_true hz
  simpa only [Subgroup.coe_mul, hs1] using hy

theorem center_O3sub : Subgroup.center O3sub = Subgroup.zpowers s1sub := by
  apply le_antisymm
  · intro x hx
    have hs1 : (s1sub : P45) = sigma1 := rfl
    have hxall : (O3 ()).all (fun y => decide ((x : P45) * y = y * (x : P45))) = true := by
      apply List.all_eq_true.2
      intro y hy
      have hcomm : (x : ↥O3sub) * (⟨y, hy⟩ : ↥O3sub) = (⟨y, hy⟩ : ↥O3sub) * (x : ↥O3sub) := by
        rw [Subgroup.mem_center_iff] at hx
        exact (hx ⟨y, hy⟩).symm
      exact decide_eq_true (congrArg Subtype.val hcomm)
    have hxmem : (x : P45) ∈
        (O3 ()).filter (fun z => (O3 ()).all (fun y => decide (z * y = y * z))) :=
      List.mem_filter.2 ⟨x.2, hxall⟩
    have hxfin : (x : P45) ∈ ({1, sigma1, sigma1 * sigma1} : Finset P45) := by
      rw [← Certificates.certificate946016.center_O3]
      exact List.mem_toFinset.2 hxmem
    rw [Subgroup.mem_zpowers_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxfin
    rcases hxfin with h1 | h2 | h3
    · refine ⟨0, Subtype.ext ?_⟩
      simpa [hs1] using h1.symm
    · refine ⟨1, Subtype.ext ?_⟩
      simpa [hs1] using h2.symm
    · refine ⟨2, Subtype.ext ?_⟩
      simpa [hs1, pow_two] using h3.symm
  · rw [Subgroup.zpowers_le]
    exact sigma1_mem_center_O3sub

end O3Certificate

end CFSG.RankThree.GF2n.Parrott

end

namespace CFSG.RankThree.GF2n.Parrott
open CFSG
open CFSG.ComponentClassification.CatFactsSmall.PSp43

public theorem orderOf_sigma2Q : orderOf (⟨sigma2, sigma2_mem_Q⟩ : QP45.originalSubgroup) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [Subgroup.orderOf_mk]
  exact orderOf_eq_prime CertificateChecks.Parrott946.Alg.sigma2_cube CertificateChecks.Parrott946.Alg.sigma2_ne_one

end CFSG.RankThree.GF2n.Parrott
