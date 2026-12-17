module

public import CFSG.GH74.KGroups.L28Inputs
import CFSG.Certificates.Kernel.PermCent.KGrpCSound
import Certificates.Kernel.PermCent.KG5118

public section

open CFSG.GH74.KGroups CFSG.GH74.KGroups.L28 CFSG.Certificates.Kernel.PkCV
  CFSG.Certificates.Kernel.PkCV.KGrp CFSG.Certificates.Kernel.PkEnum

namespace Certificates

open CFSG in
open CFSG.GH74 in
open CFSG.GH74.KGroups in
open CFSG.GH74.KGroups.L28 in
open CFSG.Certificates CFSG.Sporadic.Schreier CFSG.Quasithin CFSG.Blueprint Matrix in
theorem certificate5118 : (QP.check = true ∧ QP.orderCertificate = 504)
    ∧ (QA.check = true ∧ QA.orderCertificate = 1512)
    ∧ (orderIs pa 2 = true ∧ orderIs pb 3 = true ∧ pairInvB ws pa pb = true)
    ∧ (normCheck QP QA.original.toList pa pb = true)
    ∧ (centTrivCheck (elemsT QA) pa pb = true)
    ∧ (e9free (elemsT QA) = true)
    ∧ (e27free (elemsT QA) = true)
    ∧ (solvCheck (elemsT QA) (elemsT QP) = true)
    ∧ (pairCountB QP 2 3 ws = 1512) := by
  refine ⟨⟨check_certificate_of _ _ _ _ _ K5118.kQP.1,
    (orderCertificate_eq_orderV _).trans K5118.kQP.2⟩,
    ⟨check_certificate_of _ _ _ _ _ K5118.kQA.1, (orderCertificate_eq_orderV _).trans K5118.kQA.2⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ev_cOf pa, ← ev_cOf pb, orderIs_C, orderIs_C, pairInvB_C]
    exact K5118.kOrd
  · rw [← Gs03.map_ev_cOf QA.original.toList, ← ev_cOf pa, ← ev_cOf pb, norm_C]
    exact K5118.kNorm
  · rw [elemsT_eq_elemsC, ← ev_cOf pa, ← ev_cOf pb, centTriv_C]
    exact K5118.kCent
  · rw [elemsT_eq_elemsC, e9free_C]
    exact K5118.kE9
  · rw [elemsT_eq_elemsC, e27free_C]
    exact K5118.kE27
  · rw [elemsT_eq_elemsC, elemsT_eq_elemsC]
    refine solv_C _ _ _ K5118.kSolv fun c hc => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    exact pf_le_two 2 3 3 0 Nat.prime_two Nat.prime_three
  · rw [pairCount_C]
    exact K5118.kCount

end Certificates
