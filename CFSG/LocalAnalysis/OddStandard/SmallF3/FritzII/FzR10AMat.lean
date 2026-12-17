module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.FritzII.FzR10ADef
public import Aesop.Frontend
public import Aesop.Frontend.Basic
public import Mathlib.Init
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow
import CFSG.Mathlib.Data.Nat.Init

public section

namespace CFSG.OddStandard.SmallF3.FritzII

open Certificates.FzR10A

theorem fzr_a_ap_lt (m : Mat) (n : ℕ) : m.ap n < 64 := by
  rw [Mat.ap]
  omega

end CFSG.OddStandard.SmallF3.FritzII
