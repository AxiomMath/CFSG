module

public import CFSG.Monster.Existence.StdOdd.Defs
import CFSG.LieType.Chevalley.C2E6NativeF4Building

namespace CFSG.Monster.Existence.StdOdd.Cert
open CFSG.LieType.Chevalley.C2E6Std

public theorem card_rgrp :
    Nat.card Rgrp = 2 ^ 36 * 3 ^ 9 * 5 ^ 2 * 7 ^ 2 * 11 * 13 * 17 * 19 := by
  rw [card_stdGroup]
  norm_num

end CFSG.Monster.Existence.StdOdd.Cert

namespace CFSG.Monster.Existence.StdOdd.Cert
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Chevalley.C2E6Overlap
open CFSG.LieType.Chevalley.C2E6Std

public theorem rgrp_finite :
    Finite Rgrp :=
  Nat.finite_of_card_ne_zero (by rw [C2E6Std.card_stdGroup]; norm_num)

end CFSG.Monster.Existence.StdOdd.Cert
