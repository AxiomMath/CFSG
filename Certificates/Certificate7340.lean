module

public import CFSG.Quasithin.Vol2.GoldschmidtF45RuModel
import Certificates.Kernel.TitsOct.GlueLam

public section

namespace Certificates

open CertificateChecks

end Certificates

end

namespace CertificateChecks.KernelTitsOct
open CFSG.KC.TitsOctLamK
open CFSG.KD.TitsOct
open CFSG.KD.TitsOctLam
open CFSG.Quasithin
open CFSG.Quasithin.H13.F45Ru
set_option maxRecDepth 400000

public theorem _root_.Certificates.certificate7341 (j : Fin 1755) (hj : octGraph.dist (Sum.inl 0) (Sum.inl j) = 2 ∨
      octGraph.dist (Sum.inl 0) (Sum.inl j) = 4 ∨ octGraph.dist (Sum.inl 0) (Sum.inl j) = 6) :
    {c : Fin 1755 | octGraph.dist (Sum.inl 0) (Sum.inl c) = 8 ∧
        0 < octGraph.dist (Sum.inl j) (Sum.inl c) ∧ octGraph.dist (Sum.inl j) (Sum.inl c) < 8}.ncard
      ≤ 2 ^ 9 ∧
    ({c : Fin 1755 | octGraph.dist (Sum.inl 0) (Sum.inl c) = 8 ∧
        0 < octGraph.dist (Sum.inl j) (Sum.inl c) ∧ octGraph.dist (Sum.inl j) (Sum.inl c) < 8}.ncard
      = 2 ^ 9 ↔ octGraph.dist (Sum.inl 0) (Sum.inl j) = 2) := by
  rcases hj with h | h | h
  · rw [lam_of recA layA j h, Nat.eq_of_beq_eq_true lamA, h]
    norm_num
  · rw [lam_of recC layC j h, Nat.eq_of_beq_eq_true lamC, h]
    norm_num
  · rw [lam_of recD layD j h, Nat.eq_of_beq_eq_true lamD, h]
    norm_num

end CertificateChecks.KernelTitsOct
