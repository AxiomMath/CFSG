module

public import CFSG.Sporadic.J4.QT2ACons
import CFSG.Mathlib.GroupTheory.Index
import Certificates.Kernel.J4Q.C4000
import Certificates.Kernel.J4Q.C4001
public import CFSG.Sporadic.J4.QT2ARadNative
public meta import CFSG.Sporadic.J4.QT2ARadNative

public section

namespace CFSG.Sporadic.J4.QT2A

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT Matrix

theorem getD_lt_twelve {sub : List ℕ} (hsub : ∀ k ∈ sub, k < 12) (i : ℕ) : sub.getD i 0 < 12 := by
  by_cases hi : i < sub.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact hsub _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    norm_num

theorem el5_qWordG_mem_Qz (hM : MatFacts) {sub : List ℕ} (hsub : ∀ k ∈ sub, k < 12) (t : ℕ) :
    el5 (qWordG sub t) ∈ Qz := by
  unfold qWordG
  refine QuasithinUnique.A5.Dec2.el5_flatMap_mem _ _ fun i _ => ?_
  by_cases hb : t.testBit i
  · rw [ite_eq_left hb]
    exact qJ_mem_Qz hM (getD_lt_twelve hsub i)
  · rw [ite_eq_right hb, QuasithinUnique.A5.Dec2.el5_nil]
    exact Qz.one_mem

theorem qGenW_getD_ne (k : ℕ) : ∀ l ∈ qGenW.getD k [], l ≠ 0 := by
  have h := CertificateChecks.KernelJ4Q.qlet
  unfold chkQlet at h
  rw [List.all_eq_true] at h
  intro l hl
  by_cases hk : k < qGenW.length
  · rw [List.getD_eq_getElem _ _ hk] at hl
    have := List.all_eq_true.1 (h _ (List.getElem_mem hk)) l hl
    simpa using this
  · rw [List.getD_eq_default _ _ (by omega)] at hl
    simp at hl

theorem qWordG_ne (sub : List ℕ) (t : ℕ) : ∀ l ∈ qWordG sub t, l ≠ 0 := by
  intro l hl
  unfold qWordG at hl
  rw [List.mem_flatMap] at hl
  obtain ⟨i, -, hi⟩ := hl
  by_cases hb : t.testBit i
  · rw [ite_eq_left hb] at hi
    exact qGenW_getD_ne _ l hi
  · rw [ite_eq_right hb] at hi
    simp at hi

theorem Mx_conj_qWordG
    (hM : MatFacts) (sub : List ℕ) (t : ℕ) {g : J} {X : Array V2}
    (hg : Mx g = rowsMatrix X) :
    Mx (el5 (qWordG sub t) * g * (el5 (qWordG sub t))⁻¹) =
      rowsMatrix (mulRows (mulRows (wR (qWordG sub t)) X) (wR (invW (qWordG sub t)))) := by
  have hinv : (el5 (qWordG sub t))⁻¹ = el5 (invW (qWordG sub t)) := by
    rw [invW_eq]
    unfold el5
    exact (wordProd_invWord gen5 _ (qWordG_ne sub t)).symm
  rw [hinv, map_mul, map_mul, Mx_el5 hM, hg, Mx_el5 hM, rowsMatrix_mulRows, rowsMatrix_mulRows]

theorem conj_injective
    (hM : MatFacts) {sub : List ℕ} {g : J} {X : Array V2}
    (hg : Mx g = rowsMatrix X) (hd : conjDistinct (qWordG sub) X = true) :
    Function.Injective fun t : Fin 64 => el5 (qWordG sub t) * g * (el5 (qWordG sub t))⁻¹ := by
  intro i j hij
  by_contra hne
  have hne' : (i : ℕ) ≠ j := fun h => hne (Fin.ext h)
  unfold conjDistinct at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨hw, hdist⟩ := hd
  have h1 := allDistinct_spec hdist i j (by simp) (by simp) hne'
  have hwi := List.all_eq_true.1 hw _ (List.getElem_mem (by simp : (i : ℕ) < _))
  have hwj := List.all_eq_true.1 hw _ (List.getElem_mem (by simp : (j : ℕ) < _))
  simp only [List.getElem_map, List.getElem_zip, List.getElem_range] at h1 hwi hwj
  apply ne_of_eqRows_false hwi hwj h1
  rw [← Mx_conj_qWordG hM sub i hg, ← Mx_conj_qWordG hM sub j hg]
  exact congrArg Mx hij

theorem zJ_mem_Qz : zJ ∈ Qz := by
  refine mem_Qz.2 ⟨mem_Cz.2 rfl, fun v hv => ?_⟩
  have h : v ᵥ* phiM = 0 := mem_Kz.1 hv
  have h' : v ᵥ* (Mx zJ - 1) = 0 := h
  rw [h']
  exact Wz.zero_mem

theorem exists_normal_two_group_selfcentralizing_ge
    (hM : MatFacts)
    (hC : Nat.card Cz = 21799895040) :
    ∃ N : Subgroup J, Qz ≤ N ∧ N ≤ Cz ∧ (∀ c ∈ Cz, ∀ n ∈ N, c * n * c⁻¹ ∈ N) ∧ IsPGroup 2 N ∧
      ∀ q ∈ Cz, (∀ n ∈ N, q * n = n * q) → q ∈ N := by
  refine ⟨Qz ⊔ CQ, le_sup_left, sup_le Qz_le_Cz CQ_le_Cz, ?_, ?_, ?_⟩
  · intro c hc n hn
    exact conj_mem_sup Qz CQ c (fun a ha => Subgroup.mem_sup_left (Qz_conj hc ha))
      (fun b hb => Subgroup.mem_sup_right (CQ_conj hc hb)) n hn
  · exact IsPGroup.to_sup_of_normal_left' (isPGroup_Qz hM hC) (isPGroup_CQ hM hC)
      (CQ_le_Cz.trans Cz_le_normalizer_Qz)
  · intro q hq h
    have : q ∈ CQ := ⟨hq, Subgroup.mem_centralizer_iff.2 fun n hn =>
      (h n (Subgroup.mem_sup_left hn)).symm⟩
    exact Subgroup.mem_sup_right this

theorem lt_relIndex_centralizer_y5J
    (hM : MatFacts) :
    16 < (Subgroup.centralizer ({y5J} : Set J)).relIndex Qz := by
  have h := le_relIndex_centralizer_of_conj Qz y5J (n := 64) (fun t => el5 (qWordG qSub5 t))
    (fun t => el5_qWordG_mem_Qz hM (by decide) t)
    (conj_injective hM (Mx_y5J hM) CertificateChecks.KernelJ4Q.qconj5)
  omega

theorem conjDistinct_yEl {n : ℕ} (hn : n < 27) (hn0 : n ≠ 0) :
    conjDistinct (qWordG qSub) (yEl n) = true := by
  have h := CertificateChecks.KernelJ4Q.qconj_ok
  unfold chkQconj at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at h
  rcases h.2 n hn with h0 | h1
  · exact absurd h0 hn0
  · unfold conjDistinct
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact h1

end CFSG.Sporadic.J4.QT2A
