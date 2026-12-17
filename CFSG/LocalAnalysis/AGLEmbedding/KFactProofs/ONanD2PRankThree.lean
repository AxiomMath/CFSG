module

public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanD2PRankLift
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.AlphaRowSuz
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.AlphaRowONan
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.AlphaRowFi22
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.AlphaRowHNThree
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.AlphaRowLyThree
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.AlphaRowTh
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.AlphaRowFi23
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.AlphaRowCo1Three
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.AlphaRowFi24

public section

namespace CFSG.AGLEmbeddingD2

open CFSG.Blueprint CFSG.AGLEmbedding

/-! The carriers of the sporadic groups are given by `NativeSporadic.Carrier`, a definition by
cases on the sporadic name, so instance search cannot see through them.  The instances below make
`Finite (NativeSporadic.Carrier s)` synthesizable for the carriers used in this file.  They are
`local`, so that they are not picked up by instance search in importing modules. -/

local instance finite_carrier_Suz_three : Finite (NativeSporadic.Carrier .Suz) :=
  inferInstanceAs (Finite NativeSporadic.Suz)

local instance finite_carrier_ONan_three : Finite (NativeSporadic.Carrier .ONan) :=
  inferInstanceAs (Finite NativeSporadic.ON)

local instance finite_carrier_Fi22_three : Finite (NativeSporadic.Carrier .Fi22) :=
  inferInstanceAs (Finite NativeSporadic.Fi22)

local instance finite_carrier_HN_three : Finite (NativeSporadic.Carrier .HN) :=
  inferInstanceAs (Finite NativeSporadic.HN)

local instance finite_carrier_Ly_three : Finite (NativeSporadic.Carrier .Ly) :=
  inferInstanceAs (Finite NativeSporadic.Ly)

local instance finite_carrier_Th_three : Finite (NativeSporadic.Carrier .Th) :=
  inferInstanceAs (Finite NativeSporadic.Th)

local instance finite_carrier_Fi23_three : Finite (NativeSporadic.Carrier .Fi23) :=
  inferInstanceAs (Finite NativeSporadic.Fi23)

local instance finite_carrier_Co1_three : Finite (NativeSporadic.Carrier .Co1) :=
  inferInstanceAs (Finite NativeSporadic.Co1)

local instance finite_carrier_Fi24Prime_three : Finite (NativeSporadic.Carrier .Fi24Prime) :=
  inferInstanceAs (Finite NativeSporadic.Fi24prime)

theorem three_le_pRank_Suz_three :
    3 ≤ Open.pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .Suz)) :=
  ModuleDatum.three_le_pRank Nat.prime_three (by norm_num) moduleDatum_Suz_three

theorem three_le_pRank_ONan_three :
    3 ≤ Open.pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .ONan)) :=
  AbelianSylowDatum.three_le_pRank Nat.prime_three
    (by
      show 3 ^ 3 ∣ Nat.card NativeSporadic.ON
      rw [CFSG.Sporadic.ON.card_ON_eq]
      norm_num)
    abelianSylowDatum_ON_three

theorem three_le_pRank_Fi22_three :
    3 ≤ Open.pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .Fi22)) :=
  ModuleDatum.three_le_pRank Nat.prime_three (by norm_num) moduleDatum_Fi22_three

theorem three_le_pRank_HN_three :
    3 ≤ Open.pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .HN)) :=
  ModuleDatum.three_le_pRank Nat.prime_three (by norm_num) moduleDatum_HN_three

theorem three_le_pRank_Ly_three :
    3 ≤ Open.pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .Ly)) :=
  ModuleDatum.three_le_pRank Nat.prime_three (by norm_num) moduleDatum_Ly_three

theorem three_le_pRank_Th_three :
    3 ≤ Open.pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .Th)) :=
  ModuleDatum.three_le_pRank Nat.prime_three (by norm_num) moduleDatum_Th_three

theorem three_le_pRank_Fi23_three :
    3 ≤ Open.pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .Fi23)) :=
  ModuleDatum.three_le_pRank Nat.prime_three (by norm_num) moduleDatum_Fi23_three

theorem three_le_pRank_Co1_three :
    3 ≤ Open.pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .Co1)) :=
  ModuleDatum.three_le_pRank Nat.prime_three (by norm_num) moduleDatum_Co1_three

theorem three_le_pRank_Fi24Prime_three :
    3 ≤ Open.pRank 3 (⊤ : Subgroup (NativeSporadic.Carrier .Fi24Prime)) :=
  ModuleDatum.three_le_pRank Nat.prime_three (by norm_num) moduleDatum_Fi24_three

end CFSG.AGLEmbeddingD2
