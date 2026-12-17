module

public import CFSG.Monster.Existence.BabyOrder
public import CFSG.Monster.B.Pinned.Primes.SeedGL
public import CFSG.RankThree.Native.FiveLocalBasic

public section

namespace CFSG.RankThree.Native

open CFSG.Monster.B CFSG.Monster.B.Pinned CFSG.Blueprint FiveLocal
open CFSG.Monster.Existence (eB betaStd betaStd_explicit betaRow_eB card_nativeB)

instance bFiveFinite : Finite NativeSporadic.B := finite_B

end CFSG.RankThree.Native
