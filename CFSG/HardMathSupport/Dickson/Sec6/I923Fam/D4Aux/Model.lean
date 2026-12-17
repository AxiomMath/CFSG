module

public import CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross.W2.D4TrialityAux.Transport
public import CFSG.HardMathSupport.Dickson.Sec6.I923Aux.LieArith
public import CFSG.HardMathSupport.Dickson.Sec6.I923Aux.Transfer
public import CFSG.RankThree.PartOne.S11c.Sec66ClassCommon
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.HardMathSupport.Dickson.Sec6.I923.D4Aux

open CFSG.Open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.Assembly.LowTwoRank
  CFSG.HardMathSupport.Solomon.Coordinator
  CFSG.HardMathSupport.Solomon.LocalBalance.Lemma514CoverNs
  CFSG.RankThree.PartOne.KCOrthogonalSubfield
  CFSG.ComponentClassification.CatalogueBOrthogonalPointData
  CFSG.ComponentClassification.CatLeaf
open CFSG.HardMathSupport.Dickson.Sec6.I923
open CFSG.HardMathSupport.Dickson.LocalTwoBalance.Cross (nonempty_matrixProjective_equiv_adjointGroup)

set_option linter.unusedSectionVars false

section Model


theorem finite_adjointD4 (K : Type) [Field K] [Finite K] : Finite (adjointGroup Tag.D4 K) := by
  have : Finite (ModGL Tag.D4 K) := CFSG.LieType.Chevalley.finite_modGL
  infer_instance

theorem lieModel_adjointD4 {ℓ d : ℕ} (hℓ : ℓ.Prime) (hd : 1 ≤ d) (k : Type) [Field k] [Finite k]
    (hk : Nat.card k = ℓ ^ d) : LieModel (adjointGroup Tag.D4 k) .POmegaPlus 4 ℓ d := by
  obtain ⟨e⟩ :=
    CFSG.HardMathSupport.Lang.Coordinator.D4Bridge.nonempty_statedProj_equiv_adjointGroup k
  exact (CFSG.RankThree.PartOne.Sec66T.lieModel_classical_iff (by decide)).mpr
    ⟨⟨hℓ, hd, le_rfl⟩, k, inferInstance, inferInstance, hk, ⟨e.symm⟩⟩

theorem not_typeL2_adjointD4 (hO : LieOrderFormulasInput) {ℓ d : ℕ} (hℓ : ℓ.Prime) (hd : 1 ≤ d)
    (k : Type) [Field k] [Finite k] (hk : Nat.card k = ℓ ^ d) :
    ∀ r : ℕ, 10 ≤ r → ¬ IsTypeL2 r (adjointGroup Tag.D4 k) := by
  intro r hr
  obtain ⟨hs, hnab⟩ := LocalAnalysis.GLTheoremB.MovingAround.Inputs141d.isSimpleGroup_adjointGroup_D4' k
  exact not_typeL2_of_lieModel hO ⟨hℓ, hd, le_rfl⟩ (lieModel_adjointD4 hℓ hd k hk) (by decide)
    (by simp) (GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hnab) hr

end Model

end CFSG.HardMathSupport.Dickson.Sec6.I923.D4Aux
