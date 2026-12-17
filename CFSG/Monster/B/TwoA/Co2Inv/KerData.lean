
module


public import Certificates.Certificate16000

public section

namespace CFSG.Monster.B.TwoA.Co2Inv

open CFSG.Monster CFSG.Monster.Code CFSG.Monster.B.Co2 CFSG.Monster.VisCert
  CFSG.Monster.B.TwoA.Census

theorem translationLabels_lt
    (j : ℕ) (hj : j < 16) : translationLabels[j]! < 16 :=
  (CertificateChecks.Batch16000.translationLabels_spec_1 j hj).1

theorem affMask_inj
    {e l e' l' : ℕ} (he : e < 2) (hl : l < 16) (he' : e' < 2) (hl' : l' < 16)
    (h : affMask e l = affMask e' l') : e = e' ∧ l = l' := by
  have := CertificateChecks.Batch16000.affMask_beq_8 e he l hl e' he' l' hl'
  rw [h, beq_self_eq_true, eq_comm, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at this
  exact this

end CFSG.Monster.B.TwoA.Co2Inv
