module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23d.Defs
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.StatementsRootModule
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23a.Holds
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23c.Transfer
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23d.FlagGeneric
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23.KTab23d.LeviFactBridge
import CFSG.Quasithin.Vol2.KGNatSL3Levi
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.KTabD

open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open scoped commutatorElement

theorem kTab23d_sl3 {W : Type} [CommGroup W] [Finite W] (H : Subgroup (MulAut W)) (n : ℕ)
    (hnat : IsNaturalClassicalModule H n) (hperf : ⁅H, H⁆ = H) (hn : 3 ≤ n) (S : Sylow 2 ↥H)
    (h : IsSLn ↥H 3 n ∧ CFSG.Quasithin.BinaryNaturalSL H ⊤ ⊥ 3 n) :
    IsL2 (Bar2 (Hinf (pointStab H S))) n := by
  obtain ⟨-, K, hKf, hKfin, hK, π, hπ⟩ := h
  let := hKf
  let := hKfin
  have : CharP K 2 := charP_two_D4 hK (by omega)
  obtain ⟨-, e, -⟩ := KTabC.exists_natEquiv (K := K) ⟨π, hπ⟩
  have hW : ∀ w : W, w ^ 2 = 1 := fun w => pow_two_eq_one_of_natEquiv e w
  obtain ⟨hcard, -, -⟩ := kTab23a_holds W H n hnat hperf S
  have hflag := isFlagW_fixedPoint H S (2 ^ n) hcard
  have hsyl := isSylowTwoOf_map H S
  exact isL2_bar2_hinf_pointStab_of_levi H S (by omega) hK
    (CFSG.Quasithin.Vol2.KGNat.factLeviSL3_holds K n (by omega) hK W hW H ⊥ π hπ
      _ hsyl 1 _ (Or.inl rfl) hflag)

end CFSG.LocalAnalysis.UniquenessCase.UC22.KTabD
