module

public import Certificates.Certificate17007
public import Certificates.Certificate7950
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Sporadic.Schreier.J4SSylowBase


public section

namespace CFSG.Quasithin.S143

namespace A6Model



structure Conf6Plus (c : Mat4) (Vl Vr : List (Equiv.Perm (Fin 6))) (s : Equiv.Perm (Fin 6)) : Prop where
  conf : Conf6 c Vl s
  odd : OddCases Vl s
  swap : ∀ p : Fin 6, s p ≠ p → s = Equiv.swap p (s p)
  rEven : ∀ w : Fin 6 → ZMod 2, VanL Vr w → wEven w
  vr_sign : ∀ σ ∈ Vr, σ.sign = 1
  rMoves : ∀ p : Fin 6, s p ≠ p → ∃ σ ∈ Vr, σ p ≠ p

set_option maxRecDepth 100000 in
theorem conf6plus_one :
    Conf6Plus c1 Vl1 Vr1 (Equiv.swap 3 4) :=
  ⟨conf6_one, CertificateChecks.Batch17007.oddCases_one_2, Certificates.certificate7950.1,
    Certificates.certificate7950.2.1,
    Certificates.certificate7950.2.2.1,
    Certificates.certificate7950.2.2.2.1⟩

set_option maxRecDepth 100000 in
theorem conf6plus_two :
    Conf6Plus c2 Vl2 Vr2 (Equiv.swap 0 4) :=
  ⟨conf6_two, CertificateChecks.Batch17007.oddCases_two_3, Certificates.certificate7950.2.2.2.2.1,
    Certificates.certificate7950.2.2.2.2.2.1,
    Certificates.certificate7950.2.2.2.2.2.2.1,
    Certificates.certificate7950.2.2.2.2.2.2.2⟩

end A6Model

end CFSG.Quasithin.S143
