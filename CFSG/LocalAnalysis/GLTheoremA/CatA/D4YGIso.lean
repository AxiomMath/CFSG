module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.D4YEEven
public import CFSG.LocalAnalysis.GLTheoremA.CatA.D4XFIso
public import CFSG.RankThree.PartOne.KC.OrthogonalSubfieldD4
public import CFSG.RankThree.PartOne.KC.OrthogonalSubfieldForms
public import CFSG.Blueprint.LieModelAPI
public import CFSG.HardMathSupport.Solomon.Coordinator.C25Borel
public import CFSG.HardMathSupport.Solomon.Coordinator.C25D44
public import CFSG.HardMathSupport.Solomon.Coordinator.C25Two
public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6D62
public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6E66
public import CFSG.LargeExtraspecial.OfFStar
public import CFSG.LocalAnalysis.AGLEmbedding.KFactProofs.ONanChevInnerCover
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.TypeB2
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.Unitary
public import CFSG.Models.Transport
public import CFSG.Quasithin.Background.A3Structure319
public import CFSG.Quasithin.Vol2.Ch11SecAFacts02
public import CFSG.Quasithin.Vol2.Ch11SecAFacts03
public import CFSG.Quasithin.Vol2.Ch11StatementsB
public import CFSG.Quasithin.Vol2.Ch11StatementsC
public import CFSG.RankThree.PartTwo.Census.Spin.Main
public import CFSG.RankThree.PartTwo.Sec4.Census.RankOmegaF4
public import Certificates.Certificate8171

public section

namespace CFSG.LocalAnalysis.GLTheoremA.D4Y

open scoped Matrix
open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremA
open CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.StandardType CFSG.StandardType.Triality

theorem exists_om8_of_isD4pow2 {K : Type} [Group K] {n : ℕ} (_hn : 2 ≤ n)
    (h : catalogIs K (isD4pow2 n)) :
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Finite K₀) (_ : CharP K₀ 2), Nat.card K₀ = 2 ^ n ∧
      Nonempty (K ≃* Om8 K₀) := by
  obtain ⟨i, ⟨q, hv, hp2, hex, rfl⟩, ⟨e⟩⟩ := h
  have hm := CFSG.Models.lieModel_D 4 q hv e
  have hsc : StatedClassicalModel K .POmegaPlus 4 q.p q.exponent :=
    hm.statedClassicalModel (by decide)
  obtain ⟨-, K₀, _, _, hK₀, ⟨eK⟩⟩ := hsc
  have hK₀' : Nat.card K₀ = 2 ^ n := by rw [hK₀, hp2, hex]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype K₀ := Fintype.ofFinite K₀
  have : CharP K₀ 2 := charP_of_card_eq_prime_pow (f := n)
    (by rw [← Nat.card_eq_fintype_card, hK₀'])
  have hS := RankThree.PartOne.AUTSL.matrixDerivedScalars_eq_bot (coordinateQuadPlus 4 K₀)
    ⟨CFSG.RankThree.PartOne.KCOrthogonalSubfield.stdU K₀, by
      rw [CFSG.RankThree.PartOne.KCOrthogonalSubfield.coordinateQuadPlus_stdU]
      exact one_ne_zero⟩
  exact ⟨K₀, inferInstance, inferInstance, inferInstance, hK₀',
    ⟨(coordinatePlusWitnessEquiv K₀ eK).trans
      ((QuotientGroup.quotientMulEquivOfEq hS).trans QuotientGroup.quotientBot)⟩⟩

end CFSG.LocalAnalysis.GLTheoremA.D4Y
