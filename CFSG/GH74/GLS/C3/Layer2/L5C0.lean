
module

public import CFSG.GH74.GLS.C3.Layer2.L5C0Base

public import CFSG.GH74.GLS.C3.Layer2.L5B2
public import CFSG.GH74.GLS.C3.Layer2.FinModelEnum
public meta import Mathlib.GroupTheory.SpecificGroups.Alternating
public meta import CFSG.GH74.GLS.C3.Prop121.ModelFive
public meta import CFSG.GH74.GLS.C3.Prop121.ModelFiveS
public meta import CFSG.GH74.GLS.C3.Layer2.FinModelDefs
public meta import CFSG.GH74.GLS.C3.Layer2.FinModelEmb
public meta import CFSG.GH74.GLS.C3.Layer2.FinModelEnum
public meta import CFSG.GH74.GLS.C3.Layer2.NumMoved
public meta import CFSG.GH74.GLS.C3.Layer2.L5Fin
public meta import CFSG.GH74.GLS.C3.Layer2.L5A1
public meta import CFSG.GH74.GLS.C3.Layer2.L5B2
public import CFSG.GH74.GLS.C3.Layer2.L5C0Inputs
public meta import CFSG.GH74.GLS.C3.Layer2.L5C0Inputs
public import CFSG.GH74.GLS.C3.Layer2.L5Fin
public import CFSG.GH74.GLS.C3.Layer2.L5A1Inputs
public import Certificates.Certificate5051
import CFSG.Certificates.Kernel.L5.Sh0TSound
import CFSG.Shared.Certificates.Kernel.L5.Sh0TSound

public section

namespace CFSG.GH74.GLS.C3.Layer2.L5

open Equiv Perm Subgroup CFSG.GH74.GLS.C3.Prop121 CFSG.GH74.GLS.C3.Layer2
  CFSG.GH74.GLS.C3.Layer2.Model

theorem el16_mem
    (i : Fin 16) : el16 i ∈ Rm := by
  have h := CertificateChecks.Batch5051.el16_mem_chk_0
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq] at h
  exact mem_Rm.2 (h i trivial)

theorem el16_idx16
    {r : Amb 5} (hr : r ∈ Rm) : el16 (idx16 r) = r := by
  have h := CertificateChecks.Batch5051.el16_idx16_chk_2
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h r (mem_Rm.1 hr)

theorem idx16_mul
    {r s : Amb 5} (hr : r ∈ Rm) (hs : s ∈ Rm) :
    idx16 (r * s) = xor16 (idx16 r) (idx16 s) := by
  have h1 : r * s ∈ Rm := Rm.mul_mem hr hs
  have e : el16 (idx16 (r * s)) = el16 (xor16 (idx16 r) (idx16 s)) := by
    rw [el16_idx16 h1, CertificateChecks.Batch5051.c51_E_xor, el16_idx16 hr, el16_idx16 hs]
  have := congrArg idx16 e
  rwa [CertificateChecks.Batch5051.c51_idxE, CertificateChecks.Batch5051.c51_idxE] at this

theorem yy5_mem : yy5 ∈ T5 := mem_T5_of_b CertificateChecks.Batch5051.yy5_mem_check_52

theorem yy5_not_mem : yy5 ∉ Rm := by
  intro h
  have : yy5 ∈ Rml := mem_Rm.1 h
  revert this
  exact CertificateChecks.Batch5051.yy5_not_mem_check_51

theorem T5_cases
    {t : Amb 5} (ht : t ∈ T5) : t ∈ Rm ∨ t * yy5 ∈ Rm := by
  have h := CertificateChecks.Batch5051.T5_cases_chk_5
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  rcases h t (mem_allT5.2 ht) with h1 | h1
  · exact Or.inl (mem_Rm.2 h1)
  · exact Or.inr (mem_Rm.2 h1)

theorem actF_yy5 (i : Fin 16) : actF yy5 i = yHat i := by
  have h := CertificateChecks.Batch5051.actF_yy5_chk_6
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq] at h
  exact h i trivial

theorem actF_wm (i : Fin 16) : actF wm i = wHat i := by
  have h := CertificateChecks.Batch5051.actF_wm_chk_7
  simp only [List.all_eq_true, List.mem_finRange, decide_eq_true_eq] at h
  exact h i trivial

@[expose] def Sh0 : Subgroup (Perm (Fin 16)) :=
  lsub Sh0L CertificateChecks.Batch5051.one_mem_Sh0L_16
    (by simpa only [mulClosedChkP, List.all_eq_true, decide_eq_true_eq] using CertificateChecks.Batch5065.sh0_mul)
    (by simpa only [invClosedChkP, List.all_eq_true, decide_eq_true_eq] using CertificateChecks.Batch5051.Sh0L_inv_chk_13)

@[expose] def Sh1 : Subgroup (Perm (Fin 16)) :=
  lsub Sh1L one_mem_Sh1L
    (by simpa only [mulClosedChkP, List.all_eq_true, decide_eq_true_eq] using CertificateChecks.Batch5051.Sh1L_mul_chk_14)
    (by simpa only [invClosedChkP, List.all_eq_true, decide_eq_true_eq] using CertificateChecks.Batch5051.Sh1L_inv_chk_15)

theorem mem_Sh0 {p : Perm (Fin 16)} : p ∈ Sh0 ↔ p ∈ Sh0L := Iff.rfl

theorem mem_Sh1 {p : Perm (Fin 16)} : p ∈ Sh1 ↔ p ∈ Sh1L := Iff.rfl

theorem card_Sh0 : Nat.card Sh0 = 128 := by
  rw [natCard_eq_length Sh0 Sh0L CertificateChecks.Batch5051.Sh0L_nodup_8 (fun p => Iff.rfl)]
  exact Certificates.Kernel.L5S.sh0L_length

theorem card_Sh1 : Nat.card Sh1 = 128 := by
  rw [natCard_eq_length Sh1 Sh1L CertificateChecks.Batch5051.Sh1L_nodup_10 (fun p => Iff.rfl)]
  exact CertificateChecks.Batch5051.Sh1L_length_11

@[expose] def elT
    (i : Fin 16) : ↥T5 := ⟨el16 i, Rm_le_T5 (el16_mem i)⟩

@[expose] def x0T5 : ↥T5 := ⟨f1, CFSG.GH74.GLS.C3.Prop121.f1_mem_T5⟩

theorem emb48_mem0
    {t : Amb 5} (ht : t ∈ T5) : emb48 tr16 yHat t ∈ Sh0 := by
  have h := CertificateChecks.Batch5051.emb48_mem0_chk_21
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h t (mem_allT5.2 ht)

theorem emb48_mem1
    {t : Amb 5} (ht : t ∈ T5) : emb48 tr1 yHat1 t ∈ Sh1 := by
  have h := CertificateChecks.Batch5051.emb48_mem1_chk_22
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h t (mem_allT5.2 ht)

theorem emb48_mul0 {s t : Amb 5} (hs : s ∈ T5) (ht : t ∈ T5) :
    emb48 tr16 yHat (s * t) = emb48 tr16 yHat s * emb48 tr16 yHat t := by
  have h := CertificateChecks.Batch5051.emb48_mul0_chk_17
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h s (mem_allT5.2 hs) t (mem_allT5.2 ht)

theorem emb48_mul1 {s t : Amb 5} (hs : s ∈ T5) (ht : t ∈ T5) :
    emb48 tr1 yHat1 (s * t) = emb48 tr1 yHat1 s * emb48 tr1 yHat1 t := by
  have h := CertificateChecks.Batch5051.emb48_mul1_chk_18
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h s (mem_allT5.2 hs) t (mem_allT5.2 ht)

theorem emb48_inj0 {s t : Amb 5} (hs : s ∈ T5) (ht : t ∈ T5)
    (h : emb48 tr16 yHat s = emb48 tr16 yHat t) : s = t := by
  have h1 := CertificateChecks.Batch5051.emb48_inj0_chk_19
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h1
  exact h1 s (mem_allT5.2 hs) t (mem_allT5.2 ht) h

theorem emb48_inj1 {s t : Amb 5} (hs : s ∈ T5) (ht : t ∈ T5)
    (h : emb48 tr1 yHat1 s = emb48 tr1 yHat1 t) : s = t := by
  have h1 := CertificateChecks.Batch5051.emb48_inj1_chk_20
  simp only [List.all_eq_true, imp_eq_true, decide_eq_true_eq] at h1
  exact h1 s (mem_allT5.2 hs) t (mem_allT5.2 ht) h

@[expose] def embHom0 : ↥T5 →* ↥Sh0 where
  toFun t := ⟨emb48 tr16 yHat t, emb48_mem0 t.2⟩
  map_one' := Subtype.ext CertificateChecks.Batch5051.emb48_one0_29
  map_mul' s t := Subtype.ext (emb48_mul0 s.2 t.2)

@[expose] def embHom1 : ↥T5 →* ↥Sh1 where
  toFun t := ⟨emb48 tr1 yHat1 t, emb48_mem1 t.2⟩
  map_one' := Subtype.ext CertificateChecks.Batch5051.emb48_one1_30
  map_mul' s t := Subtype.ext (emb48_mul1 s.2 t.2)

theorem embHom0_injective :
    Function.Injective embHom0 := fun s t h =>
  Subtype.ext (emb48_inj0 s.2 t.2 (congrArg Subtype.val h))

theorem embHom1_injective :
    Function.Injective embHom1 := fun s t h =>
  Subtype.ext (emb48_inj1 s.2 t.2 (congrArg Subtype.val h))

@[expose] def RsubP0 : Subgroup (Perm (Fin 16)) :=
  lsubP RhatL0 CertificateChecks.Batch5051.one_mem_RhatL0_31 CertificateChecks.Batch5051.RhatL0_mul_chk_36 CertificateChecks.Batch5051.RhatL0_inv_chk_37

@[expose] def RsubP1 : Subgroup (Perm (Fin 16)) :=
  lsubP RhatL1 CertificateChecks.Batch5051.one_mem_RhatL1_32 CertificateChecks.Batch5051.RhatL1_mul_chk_38 CertificateChecks.Batch5051.RhatL1_inv_chk_39

@[expose] def R1subP :
    Subgroup (Perm (Fin 16)) := lsubP R1L CertificateChecks.Batch5051.one_mem_R1L_33 CertificateChecks.Batch5051.R1L_mul_chk_40 CertificateChecks.Batch5051.R1L_inv_chk_41

@[expose] def S0subP0 :
    Subgroup (Perm (Fin 16)) := lsubP S0L0 CertificateChecks.Batch5051.one_mem_S0L0_34 CertificateChecks.Batch5051.S0L0_mul_chk_42 CertificateChecks.Batch5051.S0L0_inv_chk_43

@[expose] def S0subP1 :
    Subgroup (Perm (Fin 16)) := lsubP S0L1 CertificateChecks.Batch5051.one_mem_S0L1_35 CertificateChecks.Batch5051.S0L1_mul_chk_44 CertificateChecks.Batch5051.S0L1_inv_chk_45

theorem mem_RsubP0
    {p : Perm (Fin 16)} : p ∈ RsubP0 ↔ p ∈ RhatL0 := Iff.rfl
theorem mem_RsubP1
    {p : Perm (Fin 16)} : p ∈ RsubP1 ↔ p ∈ RhatL1 := Iff.rfl
theorem mem_R1subP
    {p : Perm (Fin 16)} : p ∈ R1subP ↔ p ∈ R1L := Iff.rfl
theorem mem_S0subP0
    {p : Perm (Fin 16)} : p ∈ S0subP0 ↔ p ∈ S0L0 := Iff.rfl
theorem mem_S0subP1
    {p : Perm (Fin 16)} : p ∈ S0subP1 ↔ p ∈ S0L1 := Iff.rfl

end CFSG.GH74.GLS.C3.Layer2.L5
