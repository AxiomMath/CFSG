module

public import CFSG.Certificates.Kernel.O8EnumProved
public import CFSG.Certificates.Kernel.O8FindProved
public import CFSG.Certificates.Kernel.O8ListProved
public import CFSG.Certificates.Kernel.O8MulProved
public import CFSG.Certificates.Kernel.O8VecProved

public section

namespace CFSG.KC.O8

open CFSG.EvenSmallLie.OmegaEight.Stage2

theorem enum_sound {G GI D : Nat → Nat} {ng m z nb : Nat} (hm : m ≤ 256 * nb) (hm' : m < 2 ^ 17)
    (_hng : ng < 32) (hh : enumHeadOK G GI ng m D z = true)
    (hb : ∀ b < nb, enumBlockOK G ng m D b = true) :
    enumOK (genPairsK G GI ng) (decE D m) = true := by
  apply enum_sound_proved <;> assumption

end CFSG.KC.O8

end
