module

public import Certificates.Data.FzR10A
import Aesop.Frontend
import Aesop.Frontend.Basic
import Mathlib.Init
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow

namespace CFSG.OddStandard.SmallF3.FritzII
open Certificates.FzR10A

public theorem fzrAux_addP_hi (p q : ℕ) :
    addP p q / 8 % 8 = (p / 8 % 8 + q / 8 % 8) % 8 := by
  simp only [addP]; omega

end CFSG.OddStandard.SmallF3.FritzII

namespace CFSG.OddStandard.SmallF3.FritzII
open Certificates.FzR10A

public theorem fzrAux_addP_lo (p q : ℕ) : addP p q % 8 = (p % 8 + q % 8) % 8 := by
  simp only [addP]; omega

end CFSG.OddStandard.SmallF3.FritzII
