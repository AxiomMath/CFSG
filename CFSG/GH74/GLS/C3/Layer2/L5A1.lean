
module

public import CFSG.GH74.GLS.C3.Layer2.L5A1Base

public import CFSG.GH74.GLS.C3.Layer2.L5Fin
public meta import Mathlib.GroupTheory.SpecificGroups.Alternating
public meta import CFSG.GH74.GLS.C3.Prop121.ModelFive
public meta import CFSG.GH74.GLS.C3.Layer2.FinModelDefs
public meta import CFSG.GH74.GLS.C3.Layer2.FinModelEmb
public meta import CFSG.GH74.GLS.C3.Layer2.NumMoved
public meta import CFSG.GH74.GLS.C3.Layer2.L5Fin
public import CFSG.GH74.GLS.C3.Layer2.L5A1Inputs
public meta import CFSG.GH74.GLS.C3.Layer2.L5A1Inputs
public import Certificates.Certificate5045

public section

namespace CFSG.GH74.GLS.C3.Layer2.L5

open Equiv Perm Subgroup CFSG.GH74.GLS.C3.Prop121 CFSG.GH74.GLS.C3.Layer2
  CFSG.GH74.GLS.C3.Layer2.Model

@[expose] def Pm : Subgroup (Amb 5) :=
  lsub Pml one_mem_Pml (mul_of_chk CertificateChecks.Batch5045.Pml_mul_chk_0) (inv_of_chk CertificateChecks.Batch5045.Pml_inv_chk_1)

@[expose] def Qm : Subgroup (Amb 5) :=
  lsub Qml one_mem_Qml (mul_of_chk CertificateChecks.Batch5045.Qml_mul_chk_2) (inv_of_chk CertificateChecks.Batch5045.Qml_inv_chk_3)

@[expose] def Rm : Subgroup (Amb 5) :=
  lsub Rml CertificateChecks.Batch5045.one_mem_Rml_6 (mul_of_chk CertificateChecks.Batch5045.Rml_mul_chk_4) (inv_of_chk CertificateChecks.Batch5045.Rml_inv_chk_5)

theorem mem_Pm {p : Amb 5} : p ∈ Pm ↔ p ∈ Pml := Iff.rfl

theorem mem_Qm {p : Amb 5} : p ∈ Qm ↔ p ∈ Qml := Iff.rfl

theorem mem_Rm {p : Amb 5} : p ∈ Rm ↔ p ∈ Rml := Iff.rfl

theorem card_Pm : Nat.card Pm = 4 := by
  rw [natCard_eq_length Pm Pml CertificateChecks.Batch5045.Pml_nodup_7 (fun p => Iff.rfl)]
  rfl

theorem card_Qm : Nat.card Qm = 4 := by
  rw [natCard_eq_length Qm Qml CertificateChecks.Batch5045.Qml_nodup_8 (fun p => Iff.rfl)]
  rfl

theorem card_Rm : Nat.card Rm = 16 := by
  rw [natCard_eq_length Rm Rml CertificateChecks.Batch5045.Rml_nodup_9 (fun p => Iff.rfl)]
  rfl

theorem Pm_le_Rm : Pm ≤ Rm := fun p hp => by
  have h := CertificateChecks.Batch5045.Pml_sub_chk_10
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h p hp

theorem Qm_le_Rm : Qm ≤ Rm := fun p hp => by
  have h := CertificateChecks.Batch5045.Qml_sub_chk_11
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h p hp

theorem Rm_eq_sup : Pm ⊔ Qm = Rm := by
  apply le_antisymm (sup_le Pm_le_Rm Qm_le_Rm)
  intro r hr
  have h := CertificateChecks.Batch5045.Rml_prod_chk_12
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, q, hq, rfl⟩ := h r hr
  exact mul_mem (Subgroup.mem_sup_left hp) (Subgroup.mem_sup_right hq)

theorem Pm_inf_Qm : Pm ⊓ Qm = ⊥ := by
  rw [eq_bot_iff]
  rintro p ⟨hP, hQ⟩
  have h := CertificateChecks.Batch5045.Pml_Qml_chk_13
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h
  exact Subgroup.mem_bot.2 (h p hP hQ)

theorem Rm_comm : ∀ a ∈ Rm, ∀ b ∈ Rm, a * b = b * a := by
  have h := CertificateChecks.Batch5045.Rml_comm_chk_14
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact fun a ha b hb => h a ha b hb

theorem Rm_sq : ∀ a ∈ Rm, a * a = 1 := by
  have h := CertificateChecks.Batch5045.Rml_sq_chk_15
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact fun a ha => h a ha

theorem PQ_comm : ∀ p ∈ Pm, ∀ q ∈ Qm, p * q = q * p :=
  fun p hp q hq => Rm_comm p (Pm_le_Rm hp) q (Qm_le_Rm hq)

theorem Rm_le_T5 : Rm ≤ T5 := fun p hp => by
  have h := CertificateChecks.Batch5045.Rml_T5_chk_16
  simp only [List.all_eq_true] at h
  exact mem_T5_of_b (h p hp)

theorem Pm_le_T5 : Pm ≤ T5 := Pm_le_Rm.trans Rm_le_T5

theorem Qm_le_T5 : Qm ≤ T5 := Qm_le_Rm.trans Rm_le_T5

theorem wm_mem_Km : wm ∈ Km :=
  Certificates.certificate5045.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem wm_comm_Q : ∀ q ∈ Qm, wm * q = q * wm := by
  have h := CertificateChecks.Batch5045.wm_comm_Q_chk_20
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact fun q hq => h q hq

theorem wm_norm_P : ∀ p ∈ Pm, wm * p * wm⁻¹ ∈ Pm := by
  have h := CertificateChecks.Batch5045.wm_norm_P_chk_21
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact fun p hp => h p hp

theorem wm_free : ∀ p ∈ Pm, p ≠ 1 → wm * p * wm⁻¹ ≠ p := by
  have h := CertificateChecks.Batch5045.wm_free_chk_22
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h
  exact fun p hp hp1 => h p hp hp1

theorem wm_norm_R : ∀ r ∈ Rm, wm * r * wm⁻¹ ∈ Rm := by
  have h := CertificateChecks.Batch5045.wm_norm_R_chk_23
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact fun r hr => h r hr

theorem Qm_coord {g : Amb 5} (hg : g ∈ T5) : g.1 = 1 ↔ g ∈ Qm := by
  have h := CertificateChecks.Batch5045.Qm_coord_chk_24
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h g (mem_allT5.2 hg)

theorem Pm_coord {g : Amb 5} (hg : g ∈ T5) : g.2 = 1 ↔ g ∈ Pm := by
  have h := CertificateChecks.Batch5045.Pm_coord_chk_25
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h g (mem_allT5.2 hg)

theorem T5_inf_Km : T5 ⊓ Km = Pm := by
  ext g
  rw [Subgroup.mem_inf]
  constructor
  · rintro ⟨hT, hK⟩
    exact (Pm_coord hT).1 (mem_Km.1 hK).1
  · intro hP
    refine ⟨Pm_le_T5 hP, ?_⟩
    rw [mem_Km]
    refine ⟨(Pm_coord (Pm_le_T5 hP)).2 hP, ?_⟩
    exact T5_sign_of_snd (Pm_le_T5 hP) ((Pm_coord (Pm_le_T5 hP)).2 hP)

theorem FIN1
    {u v : Amb 5} (hu : u ∈ Rm) (hv : v ∈ Rm) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huv : u ≠ v)
    (hwu : wm * u * wm⁻¹ ∈ [u, v, u * v]) (hwv : wm * v * wm⁻¹ ∈ [u, v, u * v]) :
    (u ∈ Pm ∧ v ∈ Pm) ∨ (u ∈ Qm ∧ v ∈ Qm) := by
  have h := CertificateChecks.Batch5045.FIN1_chk_26
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h
  exact h u hu v hv hu1 hv1 huv ⟨hwu, hwv⟩

theorem FIN2
    {u v : Amb 5} (hu : u ∈ Rm) (hv : v ∈ Rm) (hu1 : u ≠ 1) (hv1 : v ≠ 1) (huv : u ≠ v)
    (hQ : u ∉ Qm ∧ v ∉ Qm ∧ u * v ∉ Qm) (hP : u ∈ Pm ∨ v ∈ Pm ∨ u * v ∈ Pm) :
    wm * u * wm⁻¹ ∈ [u, v, u * v] ∨ wm * v * wm⁻¹ ∈ [u, v, u * v] ∨
      wm * (u * v) * wm⁻¹ ∈ [u, v, u * v] := by
  have h := CertificateChecks.Batch5045.FIN2_chk_27
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h
  exact h u hu v hv hu1 hv1 huv hQ hP

theorem centRm
    {g : Amb 5} (hg : g ∈ Fgrp 5) (hc : ∀ r ∈ Rm, g * r = r * g) : g ∈ Rm := by
  have h := CertificateChecks.Batch5045.centRm_chk_28
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h
  exact h g (mem_F5list.2 hg) (fun r hr => hc r hr)

theorem T5_cent_le {t : Amb 5} (ht : t ∈ T5) (htR : t ∉ Rm) :
    (allT5.filter (fun s => decide (s * t = t * s))).length ≤ 8 := by
  have h := CertificateChecks.Batch5045.T5_cent_le_chk_29
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h
  exact h t (mem_allT5.2 ht) htR

theorem Rm_prod : ∀ r ∈ Rm, ∃ p ∈ Pm, ∃ q ∈ Qm, r = p * q := by
  have h := CertificateChecks.Batch5045.Rml_prod_chk_12
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  exact fun r hr => h r hr

theorem T5_norm_Rm
    {t : Amb 5} (ht : t ∈ T5) {r : Amb 5} (hr : r ∈ Rm) : t * r * t⁻¹ ∈ Rm := by
  have h := CertificateChecks.Batch5045.T5_norm_Rm_chk_30
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h t (mem_allT5.2 ht) r hr

theorem Rm_inf_Km : Rm ⊓ Km = Pm := by
  ext g
  rw [Subgroup.mem_inf]
  constructor
  · rintro ⟨hR, hK⟩
    rw [← T5_inf_Km]
    exact ⟨Rm_le_T5 hR, hK⟩
  · intro hP
    refine ⟨Pm_le_Rm hP, ?_⟩
    have : g ∈ T5 ⊓ Km := T5_inf_Km ▸ hP
    exact this.2

theorem V4_cent
    {τ : Perm (Fin 4)} (h1 : τ * x4 = x4 * τ) (h2 : τ * y4 = y4 * τ) : τ ∈ V4l := by
  have h := CertificateChecks.Batch5045.V4_cent_chk_31
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h
  exact h τ (mem_g5Perms 4 τ) h1 h2

theorem V4_even {τ : Perm (Fin 4)} (h : τ ∈ V4l) : sign τ = 1 := by
  have h' := CertificateChecks.Batch5045.V4_even_chk_32
  simp only [List.all_eq_true, decide_eq_true_eq] at h'
  exact h' τ h

theorem f1_mem_Qm : f1 ∈ Qm := by simp [mem_Qm, Qml]

theorem f2_mem_Qm : f2 ∈ Qm := by simp [mem_Qm, Qml]

theorem Pm_le_Fgrp : Pm ≤ Fgrp 5 := Pm_le_T5.trans T5_le_Fgrp

theorem Qm_le_Fgrp : Qm ≤ Fgrp 5 := Qm_le_T5.trans T5_le_Fgrp

theorem Rm_le_Fgrp : Rm ≤ Fgrp 5 := Rm_le_T5.trans T5_le_Fgrp

end CFSG.GH74.GLS.C3.Layer2.L5
