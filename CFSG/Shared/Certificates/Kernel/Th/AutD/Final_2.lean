module

public import Certificates.Data.Th687.DModel
import CFSG.Certificates.Kernel.Spor.EnumBaseSound
import CFSG.Certificates.Kernel.Spor.RawOrbEval
import CFSG.Init.Data.List.OfFn
import Certificates.Kernel.Th.AutD.Final
import Certificates.Kernel.Th.DModel.Chk

namespace CertificateChecks.KernelTh.DModel
open CFSG.KS
open CFSG.KS.PEnum
open CertificateChecks.KernelTh
open CertificateChecks.KernelTh.AutD
open CFSG.Sporadic.Th.Recog
open CFSG.PSL3Four.Native
set_option maxRecDepth 100000

public theorem enum_ok : enumOK 51 letArr (dEnum ()) = true := by
  rw [dEnum_eq.1]
  exact dEnum_eq.2

end CertificateChecks.KernelTh.DModel

namespace CertificateChecks.KernelTh.DModel
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelTh
open CertificateChecks.KernelTh.AutD
open CFSG.Sporadic.Th.Recog
open CFSG.PSL3Four.Native
set_option maxRecDepth 100000

public theorem tc_ok : tConjCheck () = true := by
  unfold tConjCheck
  dsimp only
  rw [List.all_eq_true]
  intro j _
  obtain ⟨a, b, c, d⟩ := let_get j.isLt
  obtain ⟨a5, b5, c5, d5⟩ := let_get (j := 5) (by decide)
  have h := CFSG.KS.Raw.Orb.allN_iff.1 k_tc j.val j.isLt
  by_cases h4 : j.val = 4
  · have e4 : (j.val == 4) = true := by simp [h4]
    have e4' : Nat.beq j.val 4 = true := by rw [h4]; rfl
    rw [ite_eq_left e4, a, a5, c, c5, compU b b5, compU (cpc b b5) d, beqU (cpc (cpc b b5) d) d5]
    rw [e4'] at h
    exact h
  · have e4 : ¬ (j.val == 4) = true := by simpa using h4
    have e4' : Nat.beq j.val 4 = false := by
      cases hb : Nat.beq j.val 4
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h4
    rw [ite_eq_right e4, a, a5, c, compU b b5, compU (cpc b b5) d, beqU (cpc (cpc b b5) d) b5]
    rw [e4'] at h
    exact h

end CertificateChecks.KernelTh.DModel

namespace CertificateChecks.KernelTh.DModel
open CFSG.KC.Enum
open CFSG.KS
open CFSG.KS.Raw
open CFSG.KS.PEnum
open CertificateChecks.KernelTh
open CertificateChecks.KernelTh.AutD
open CFSG.Sporadic.Th.Recog
open CFSG.PSL3Four.Native
set_option maxRecDepth 100000

public theorem sq_ok : (sqTabs ()).length = 164 := by
  unfold sqTabs
  rw [dEnum_eq.1, penumRec_eq]
  dsimp only
  rw [Array.toList_ofFn, CFSG.ofFn_range ADE.cnt (fun i => unpack 51 6 (ADE.T i)), List.filter_map,
    List.length_map, ← List.countP_eq_length_filter, enum_parts.2.1]
  have h := Nat.eq_of_beq_eq_true k_sq
  rw [CFSG.KS.EnumBase.cntN_eq] at h
  rw [← h]
  apply List.countP_congr
  intro i hi
  have hi' : i < 3456 := List.mem_range.1 hi
  rw [Function.comp_apply, compU (cT hi') (cT hi'), idT, beqU (cpc (cT hi') (cT hi')) cE]
  rfl

end CertificateChecks.KernelTh.DModel
