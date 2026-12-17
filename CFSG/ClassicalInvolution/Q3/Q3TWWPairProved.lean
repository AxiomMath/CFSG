module

public import CFSG.ClassicalInvolution.Q3.Q3TWWOddMapPair
public import Certificates.Certificate270003
public import Certificates.Certificate270004

public section

namespace CFSG.ClassicalInvolution.Q3.Q3TW

theorem weakCT3OddMapPair_proved :
    ∀ N : ℕ, 5 ≤ N → WeakCT3OddMapPair N :=
  fun _ hN => weakCT3OddMapPair_of_collapse Certificates.certificate270003 (by omega)

end CFSG.ClassicalInvolution.Q3.Q3TW
