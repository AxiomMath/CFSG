module

public import CFSG.GH74.GLS.C3.Layer2.L5B0
public meta import Mathlib.GroupTheory.SpecificGroups.Alternating
public meta import CFSG.GH74.GLS.C3.Prop121.ModelFive
public meta import CFSG.GH74.GLS.C3.Layer2.FinModelDefs
public meta import CFSG.GH74.GLS.C3.Layer2.FinModelEmb
public meta import CFSG.GH74.GLS.C3.Layer2.NumMoved
public meta import CFSG.GH74.GLS.C3.Layer2.L5Fin
public meta import CFSG.GH74.GLS.C3.Layer2.L5A1
public import CFSG.GH74.GLS.C3.Layer2.L5B5Inputs
public meta import CFSG.GH74.GLS.C3.Layer2.L5B5Inputs
public import Certificates.Certificate5045
public import Certificates.Certificate5050

public section

namespace CFSG.GH74.GLS.C3.Layer2.L5

open Equiv Perm Subgroup CFSG.GH74.GLS.C3.Prop121 CFSG.GH74.GLS.C3.Layer2
  CFSG.GH74.GLS.C3.Layer2.Model

@[expose] def Mixm (z : Amb 5) : Prop := z ∈ Rm ∧ z ∉ Pm ∧ z ∉ Qm

theorem mixb_iff {z : Amb 5} : mixb z = true ↔ Mixm z := by
  simp [mixb, Mixm, mem_Rm, mem_Pm, mem_Qm, and_assoc]

instance :
    DecidablePred Mixm := fun z => decidable_of_iff (mixb z = true) mixb_iff

theorem T5_pow4 {t : Amb 5} (ht : t ∈ T5) : t * t * (t * t) = 1 := by
  have h := CertificateChecks.Batch5050.T5_pow4_chk_0
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h t (mem_allT5.2 ht)

theorem T5_sq_mem_R
    {t : Amb 5} (ht : t ∈ T5) : t * t ∈ Rm := by
  have h := CertificateChecks.Batch5050.T5_sq_mem_R_chk_1
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h t (mem_allT5.2 ht)

theorem T5_cent_Z
    {z : Amb 5} (hz : z ∈ T5) (hc : ∀ t ∈ T5, z * t = t * z) : z ∈ ZTl := by
  have h := CertificateChecks.Batch5050.T5_cent_Z_chk_2
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h
  exact h z (mem_allT5.2 hz) (fun t ht => hc t (mem_allT5.1 ht))

theorem ZTl_P
    {p : Amb 5} (hp : p ∈ Pm) (hz : p ∈ ZTl) : p = 1 ∨ p = e1 := by
  have h := CertificateChecks.Batch5050.ZTl_P_chk_4
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h
  exact h p hp hz

theorem e1_mem_Pm : e1 ∈ Pm := by
  rw [mem_Pm]
  exact CertificateChecks.Batch5050.e1_mem_Pm_check_13

theorem T5_cent_invol_Z
    {t : Amb 5} (ht : t ∈ T5) (ht2 : t * t ≠ 1) {s : Amb 5} (hs : s ∈ T5)
    (hs2 : s * s = 1) (hs1 : s ≠ 1) (hst : s * t = t * s) : s ∈ ZTl := by
  have h := CertificateChecks.Batch5050.T5_cent_invol_Z_chk_7
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h
  exact h t (mem_allT5.2 ht) ht2 s (mem_allT5.2 hs) hs2 hs1 hst

theorem T5_JR_conj
    {u t : Amb 5} (hu : u ∈ T5) (hu2 : u * u = 1) (huR : u ∉ Rm) (ht : t ∈ T5)
    (ht2 : t * t = 1) (htR : t ∉ Rm) : ∃ r ∈ Rm, r * u * r⁻¹ = t := by
  have h := CertificateChecks.Batch5050.T5_JR_conj_chk_8
  simp only [List.all_eq_true, imp_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨r, hr, hrt⟩ := h u (mem_allT5.2 hu) hu2 huR t (mem_allT5.2 ht) ht2 htR
  exact ⟨r, hr, hrt⟩

theorem fz_model
    {t₁ : Amb 5} (ht : t₁ ∈ T5) (hsq : t₁ * t₁ = f1) {X : Amb 5} (hX : X ∈ T5)
    (hX2 : X * X = 1) (hXm : ¬ Mixm X) {V : Amb 5} (hV : Mixm V) : t₁ * X * t₁⁻¹ ≠ X * V := by
  have h := CertificateChecks.Batch5050.fz_chk_11
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  have h2 := h t₁ (mem_allT5.2 ht) hsq X (mem_allT5.2 hX) hX2
    (by simpa [← mixb_iff] using hXm) V (mem_Rm.1 hV.1) (mixb_iff.2 hV)
  exact h2

theorem four_F
    {a b r : Amb 5} (ha : Mixm a) (hb : Mixm b) (hab : Mixm (a * b)) (hr : r ∈ Rm)
    (hr1 : r ≠ 1) (hrm : ¬ Mixm r) : Mixm (r * a) ∨ Mixm (r * b) ∨ Mixm (r * (a * b)) := by
  have h := CertificateChecks.Batch5050.four_F_chk_12
  simp only [List.all_eq_true, imp_eq_true, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true'] at h
  have := h a (mem_Rm.1 ha.1) b (mem_Rm.1 hb.1) r (mem_Rm.1 hr)
    ⟨⟨⟨⟨mixb_iff.2 ha, mixb_iff.2 hb⟩, mixb_iff.2 hab⟩, hr1⟩, by simpa [← mixb_iff] using hrm⟩
  rcases this with (h1 | h1) | h1
  · exact Or.inl (mixb_iff.1 h1)
  · exact Or.inr (Or.inl (mixb_iff.1 h1))
  · exact Or.inr (Or.inr (mixb_iff.1 h1))

end CFSG.GH74.GLS.C3.Layer2.L5
