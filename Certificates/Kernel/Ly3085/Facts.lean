
module


public import Certificates.Kernel.Ly3085.Simple

public section

namespace CertificateChecks.KernelLy

open CFSG.Sporadic.Ly

theorem card_J_S (hseed : LySeed) :
    Nat.card (J hseed) = 51765179004000000 := by
  rw [J_eq_JS hseed]
  exact card_JS

theorem isSimpleGroup_J_S (hseed : LySeed) :
    IsSimpleGroup (J hseed) := by
  rw [J_eq_JS hseed]
  exact isSimpleGroup_JS'

theorem card_Ly_S (hseed : LySeed) :
    Nat.card CFSG.Blueprint.NativeSporadic.Ly = 51765179004000000 := by
  rw [Nat.card_congr (lyEquivJ hseed).toEquiv, card_J_S hseed]

theorem isSimpleGroup_Ly_S (hseed : LySeed) :
    IsSimpleGroup CFSG.Blueprint.NativeSporadic.Ly :=
  @MulEquiv.isSimpleGroup _ _ _ _ (isSimpleGroup_J_S hseed) (lyEquivJ hseed)

end CertificateChecks.KernelLy

end
