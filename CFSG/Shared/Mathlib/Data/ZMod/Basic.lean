module

public import Certificates.Data.FzR10A
import CFSG.Mathlib.Data.Nat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

namespace CFSG.OddStandard.SmallF3.FritzII
open Certificates.FzR10A

public lemma fzrAux_ap_lo (m : Mat) (n : ℕ) :
    m.ap n % 8 = (m.a * (n % 8) + m.b * (n / 8 % 8)) % 8 := by
  simp only [Mat.ap]
  rw [Nat.add_mul_mod_self_left, Nat.mod_mod]

end CFSG.OddStandard.SmallF3.FritzII
