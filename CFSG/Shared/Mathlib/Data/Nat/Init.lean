module

public import Certificates.Data.FzR10A
import CFSG.Mathlib.Data.Nat.Init

namespace CFSG.OddStandard.SmallF3.FritzII
open Certificates.FzR10A

public lemma fzrAux_ap_one {n : ℕ} (hn : n < 64) : Mat.one.ap n = n := by
  simp only [Mat.one, Mat.ap, Nat.one_mul, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [Nat.mod_mod, Nat.mod_mod]
  exact fzrAux_num_eq hn

end CFSG.OddStandard.SmallF3.FritzII
