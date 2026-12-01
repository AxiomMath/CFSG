module

public import CFSG.Sporadic.Ly.SimpleBase

public import CFSG.Sporadic.Ly.Action

public section

namespace CFSG.Sporadic.Ly

open CFSG.Sporadic.LySchreier MulAction

open Certificates.certificate3085 (lySeed)

theorem stabilizer_root : stabilizer (J lySeed) root = lyH lySeed :=
  stabilizer_zero

theorem card_stabilizer_root :
    Nat.card (stabilizer (J lySeed) root) = 5859000000 := by
  rw [stabilizer_root]
  exact ly_certificate.2.2.2.1

end CFSG.Sporadic.Ly
