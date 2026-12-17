module

public import CFSG.LocalAnalysis.WeakClosure81.W18ASNineOrthBridge
public import CFSG.LocalAnalysis.WeakClosure81.W18ASNineWr
import CFSG.HardMathSupport.Curtis.NaturalModuleCensus.AltIb.OmegaPlusTop2
import CFSG.RankThree.PartOne.K159.Klein
import CFSG.LocalAnalysis.SeitzReduction.F4PilotLeviSp6
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.LocalAnalysis.ComponentClassification.CatLeafInputs
import CFSG.Shared.RankThree.PartOne.K159.Klein

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Open CFSG.LieType.BorelTits
open CFSG.LieType.Universal.Spin (quadPlus coe_quadPlus)
open CFSG.RankThree.PartOne.K159 CFSG.RankThree.PartOne.K159.Klein
open CFSG.RankThree.PartOne.KCOrthogonal
open CFSG.HardMathSupport.Curtis.NaturalModuleCensus.AltIb
open Matrix (SpecialLinearGroup)
open CFSG.ComponentClassification.CatLeaf (LieOrderFormulasInput lieOrderNumerator lieOrderDivisor)
open CFSG.SeitzReduction.F4Pilot (one_le_of_natCard_eq_two_pow)

theorem noSocle185Factor_orthogonalPlus_two (hO : LieOrderFormulasInput) {F : Type} [Field F]
    [Finite F] {n : ℕ} (hF : Nat.card F = 2 ^ n) :
    NoSocle185Factor ↥(CFSG.PGLModel.orthogonalPlus 2 F) := by
  have : CharP F 2 := charTwo_of_natCard_eq_two_pow hF
  have hle : (OmegaPlusCell.jProd (F := F)).range ≤ orthGroup (StatedQuadPlus 2 F) := by
    rintro _ ⟨x, rfl⟩
    exact OmegaPlusCell.jProd_mem_orthGroup x
  show NoSocle185Factor ↥(orthGroup (StatedQuadPlus 2 F))
  refine NoSocle185Factor.of_index_two
    ((OmegaPlusCell.jProd (F := F)).range.subgroupOf (orthGroup (StatedQuadPlus 2 F)))
    OmegaPlusCell.relIndex_jProd_range ?_
  exact NoSocle185Factor.of_mulEquiv
    ((MonoidHom.ofInjective OmegaPlusCell.jProd_injective).trans
      (Subgroup.subgroupOfEquivOfLe hle).symm)
    ((noSocle185Factor_sl2 hO hF).prod (noSocle185Factor_sl2 hO hF))

theorem noSocle185Factor_statedOmega_quadPlus_three (hO : LieOrderFormulasInput) {F : Type}
    [Field F] [Finite F] {n : ℕ} (hF : Nat.card F = 2 ^ n) :
    NoSocle185Factor ↥(StatedOmega (StatedQuadPlus 3 F)) := by
  have hn : 1 ≤ n := one_le_of_natCard_eq_two_pow hF
  have : CharP F 2 := charTwo_of_natCard_eq_two_pow hF
  obtain ⟨hnd, hts⟩ := CFSG.ClassicalGroups.Orthogonal.regular_quadPlus (K := F) (n := 3) le_rfl
  obtain ⟨eK⟩ := kleinCommutatorOrthogonalSix (quadPlus 3 F) hnd (by simp) hts
  let E : ↥(StatedOmega (StatedQuadPlus 3 F)) ≃* Matrix.SpecialLinearGroup (Fin 4) F :=
    (statedOmegaEquivCommutator (coe_quadPlus 3 F)).trans
      (eK.trans (CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL 4 F).symm)
  have : IsSimpleGroup (Matrix.SpecialLinearGroup (Fin 4) F) :=
    (CFSG.RankThree.PartOne.K159.Klein.sl4_isSimpleGroup_and_perfect (K := F)).1
  have : IsSimpleGroup ↥(StatedOmega (StatedQuadPlus 3 F)) := E.isSimpleGroup
  refine NoSocle185Factor.of_isSimpleGroup fun T _ hT => ⟨fun e => ?_⟩
  have hadm : StatedLieAdmissible .PSL 4 2 n :=
    ⟨Nat.prime_two, hn, by norm_num, fun h => absurd (Prod.mk.inj h).1 (by norm_num),
      fun h => absurd (Prod.mk.inj h).1 (by norm_num)⟩
  have hM : Nat.card T * lieOrderDivisor .PSL 4 (2 ^ n) = lieOrderNumerator .PSL 4 (2 ^ n) := by
    rw [ComponentClassification.CatFC.L4Order.lieOrderDivisor_psl_four hn, mul_one, ← Nat.card_congr e.toEquiv,
      Nat.card_congr E.toEquiv,
      CFSG.LocalAnalysis.ComponentInitial.LinearFlag.card_SL_eq (by norm_num), hF]
    rfl
  rcases hT.crossChar hO hadm hM with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · omega
  · omega
  · exact absurd h (by decide)

theorem noSocle185Factor_orthogonalPlus_three (hO : LieOrderFormulasInput) {F : Type} [Field F]
    [Finite F] {n : ℕ} (hF : Nat.card F = 2 ^ n) :
    NoSocle185Factor ↥(CFSG.PGLModel.orthogonalPlus 3 F) :=
  noSocle185Factor_orthogonalPlus_of_statedOmega 3
    (noSocle185Factor_statedOmega_quadPlus_three hO hF)

end CFSG.LocalAnalysis.WeakClosure81

end
