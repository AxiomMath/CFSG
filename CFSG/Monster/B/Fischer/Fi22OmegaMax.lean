module

public import Certificates.Certificate1023301
import Certificates.Kernel.Fi22Omega.Index

public section

namespace CFSG.Monster.B.Fischer

open CFSG.Certificates CFSG.Certificates.SetOrbit CFSG.HardMathSupport.Solomon.Coordinator
  CFSG.RankThree.Native CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native
open scoped Pointwise

theorem fi22Omega_card_stabilizer :
    Nat.card (MulAction.stabilizer fi22P (ptSet 3510 fi22OmegaU0)) = 1045094400 := by
  have h := (MulAction.stabilizer fi22P (ptSet 3510 fi22OmegaU0)).card_mul_index
  rw [CertificateChecks.KernelFi22Omega.index_eq, card_fi22P,
    show (64561751654400 : ℕ) = 1045094400 * 61776 by norm_num] at h
  exact Nat.eq_of_mul_eq_mul_right (by norm_num) h

end CFSG.Monster.B.Fischer

end

namespace CFSG.LocalAnalysis.AGL81I.Section3.SporCent
open Subgroup
open CFSG.Monster.B.Fischer
open CFSG.RankThree.Native
open CFSG.Certificates.SetOrbit
open scoped Pointwise

public theorem fi22_Q_le_M :
    fi22FiveQ.subgroupOf fi22P ≤ MulAction.stabilizer (↥fi22P) (ptSet 3510 fi22OmegaU0) := by
  intro q hq
  rw [mem_subgroupOf] at hq
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  exact MulAction.mem_stabilizer_iff.1 (CertificateChecks.KernelFi22Omega.fiveQ_le_stab hq)

end CFSG.LocalAnalysis.AGL81I.Section3.SporCent

namespace CFSG.LocalAnalysis.AGL81I.Section3.SporCent
open Subgroup
open CFSG.Monster.B.Fischer
open CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Certificates.SetOrbit
open scoped Pointwise

public theorem fi22_D_le_M :
    i242Y.subgroupOf fi22P ≤ MulAction.stabilizer (↥fi22P) (ptSet 3510 fi22OmegaU0) := by
  intro x hx
  rw [mem_subgroupOf] at hx
  rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  exact MulAction.mem_stabilizer_iff.1 (CertificateChecks.KernelFi22Omega.i242Y_le_stab hx)

end CFSG.LocalAnalysis.AGL81I.Section3.SporCent

namespace CFSG.LocalAnalysis.AGL81I.Section3.SporCent
open Subgroup
open CFSG.Monster.B.Fischer
open CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Certificates.SetOrbit
open scoped Pointwise

public theorem fi22_index_D_M :
    ((i242Y.subgroupOf fi22P).subgroupOf
      (MulAction.stabilizer (↥fi22P) (ptSet 3510 fi22OmegaU0))).index = 6 := by
  have h := ((i242Y.subgroupOf fi22P).subgroupOf
    (MulAction.stabilizer (↥fi22P) (ptSet 3510 fi22OmegaU0))).card_mul_index
  rw [Nat.card_congr (subgroupOfEquivOfLe fi22_D_le_M).toEquiv,
    Nat.card_congr (subgroupOfEquivOfLe i242Y_le_fi22P).toEquiv, i242_card_Y,
    fi22Omega_card_stabilizer,
    show (1045094400 : ℕ) = 174182400 * 6 by norm_num] at h
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) h

end CFSG.LocalAnalysis.AGL81I.Section3.SporCent
