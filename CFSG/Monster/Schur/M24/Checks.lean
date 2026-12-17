module

import Certificates.Kernel.Schur.Twisted
public import Certificates.Certificate9251
public import Certificates.Certificate9252
public import Certificates.Certificate9253
public import Certificates.Certificate9254
public import Certificates.Certificate9255
public import Certificates.Certificate9256
public import Certificates.Certificate9257
public import Certificates.Certificate9258
public import Certificates.Certificate9259
public import Certificates.Certificate9260
public import Certificates.Certificate9261
public import Certificates.Certificate9262
public import Certificates.Certificate9263
public import Certificates.Certificate9264
public import Certificates.Certificate9265
public import Certificates.Certificate9266

public section

namespace CFSG.Monster.Schur.M24

open CFSG.CosetTable

theorem bound_eps
    (e : Fin 5 → Bool) (he : ∃ i, e i = true) :
    Finite (PG (2 + 1) (epsRels U T5 e)) ∧ Nat.card (PG (2 + 1) (epsRels U T5 e)) ≤ 244823040 := by
  have h : e = ![e 0, e 1, e 2, e 3, e 4] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  obtain ⟨i, hi⟩ := he
  refine CertificateChecks.KernelSchur.bound_twisted _ _ _ _ _ ?_
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hi)))

end CFSG.Monster.Schur.M24
